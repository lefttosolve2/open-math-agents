import OMAReductions.R_CohenLenstraHeuristics_cohen_lenstra_imaginary_quadratic_p_sylow_conjecture_R2_H1_R2

namespace OMA.P_CohenLenstra_R2_H1_R2_H3

open scoped Classical

private lemma finite_hom {A B : Type*} [CommGroup A] [CommGroup B] [Finite A] [Finite B] :
    Finite (A →* B) :=
  Finite.of_injective (fun f : A →* B => (f : A → B)) DFunLike.coe_injective

private lemma card_le_mul_of_fiber_bound {α β : Type*} [Finite α] [Finite β]
    (Φ : α → β) (M : ℕ)
    (hfib : ∀ b : β, Nat.card {a : α // Φ a = b} ≤ M) :
    Nat.card α ≤ Nat.card β * M := by
  haveI : Fintype α := Fintype.ofFinite α
  haveI : Fintype β := Fintype.ofFinite β
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  have hsum : Fintype.card α =
      ∑ b : β, Fintype.card {a : α // Φ a = b} := by
    rw [← Fintype.card_sigma]
    exact Fintype.card_congr
      { toFun := fun a => ⟨Φ a, a, rfl⟩
        invFun := fun p => p.2.1
        left_inv := fun _ => rfl
        right_inv := fun ⟨_, _, h⟩ => by subst h; rfl }
  rw [hsum]
  calc ∑ b : β, Fintype.card {a : α // Φ a = b}
      = ∑ b : β, Nat.card {a : α // Φ a = b} :=
        Finset.sum_congr rfl fun b _ => (Nat.card_eq_fintype_card).symm
    _ ≤ ∑ _b : β, M := Finset.sum_le_sum fun b _ => hfib b
    _ = Fintype.card β * M := by simp

private lemma card_hom_le_mul_ker {A B C : Type*}
    [CommGroup A] [CommGroup B] [CommGroup C]
    [Finite A] [Finite B] [Finite C]
    (φ : B →* C) :
    Nat.card (A →* B) ≤ Nat.card (A →* C) * Nat.card (A →* φ.ker) := by
  haveI : Finite (A →* B) := finite_hom
  haveI : Finite (A →* C) := finite_hom
  haveI : Finite (A →* φ.ker) := finite_hom
  refine card_le_mul_of_fiber_bound (fun f : A →* B => φ.comp f) (Nat.card (A →* φ.ker)) ?_
  intro g
  by_cases hne : Nonempty {f : A →* B // φ.comp f = g}
  · obtain ⟨⟨f0, hf0_eq⟩⟩ := hne
    let toKer : {f : A →* B // φ.comp f = g} → (A →* φ.ker) := fun f =>
      { toFun := fun a => ⟨f.1 a * (f0 a)⁻¹, by
          rw [MonoidHom.mem_ker, map_mul, map_inv]
          have h1 : φ (f.1 a) = g a := DFunLike.congr_fun f.2 a
          have h2 : φ (f0 a) = g a := DFunLike.congr_fun hf0_eq a
          rw [h1, h2, mul_inv_cancel]⟩
        map_one' := by ext; simp
        map_mul' := fun x y => by ext; simp [mul_inv_rev]; ac_rfl }
    have hinj : Function.Injective toKer := by
      intro f1 f2 heq
      ext a
      have h := congrArg (fun h : A →* φ.ker => (h a).1) heq
      dsimp [toKer] at h
      exact mul_right_cancel h
    exact Nat.card_le_card_of_injective toKer hinj
  · haveI : IsEmpty {f : A →* B // φ.comp f = g} := not_nonempty_iff.mp hne
    simp

private lemma card_hom_elem_p_le {p : ℕ} (hp : p.Prime) :
    ∀ n : ℕ, ∀ (Q H : Type*) [CommGroup Q] [CommGroup H] [Finite Q] [Finite H],
      Nat.card Q = n → (∀ q : Q, q ^ p = 1) → Nat.card H = p →
      Nat.card (Q →* H) ≤ Nat.card Q := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro Q H _ _ _ _ hQn hQp hHp
    haveI : Fintype Q := Fintype.ofFinite Q
    haveI : Fintype H := Fintype.ofFinite H
    haveI : Finite (Q →* H) := finite_hom
    haveI : Fintype (Q →* H) := Fintype.ofFinite _
    by_cases hn1 : n ≤ 1
    · have hQ1 : Fintype.card Q ≤ 1 := by rwa [← Nat.card_eq_fintype_card, hQn]
      haveI : Subsingleton Q := Fintype.card_le_one_iff_subsingleton.mp hQ1
      haveI : Subsingleton (Q →* H) := ⟨fun f g => by ext x; rw [Subsingleton.elim x 1, map_one, map_one]⟩
      have hle1 : Nat.card (Q →* H) ≤ 1 := by
        rw [Nat.card_eq_fintype_card]
        exact Fintype.card_le_one_iff_subsingleton.mpr inferInstance
      have hQpos : 1 ≤ Nat.card Q := Nat.card_pos
      omega
    · have hQgt1 : 1 < Fintype.card Q := by rw [← Nat.card_eq_fintype_card, hQn]; omega
      obtain ⟨q0, hq0⟩ : ∃ q0 : Q, q0 ≠ 1 := by
        by_contra hall
        push Not at hall
        have hsubQ : Subsingleton Q := ⟨fun a b => by rw [hall a, hall b]⟩
        have hle1 : Fintype.card Q ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr hsubQ
        omega
      let K : Subgroup Q := Subgroup.zpowers q0
      have hord : orderOf q0 = p := by
        have hdvd : orderOf q0 ∣ p := orderOf_dvd_of_pow_eq_one (hQp q0)
        rcases hp.eq_one_or_self_of_dvd _ hdvd with h1 | hp'
        · exact absurd (orderOf_eq_one_iff.mp h1) hq0
        · exact hp'
      have hKcard : Nat.card K = p := by
        rw [Nat.card_zpowers, hord]
      have hlag : Nat.card (Q ⧸ K) * Nat.card K = Nat.card Q := by
        rw [mul_comm]
        exact Subgroup.card_mul_index K
      have hQquot_lt : Nat.card (Q ⧸ K) < n := by
        rw [hKcard, hQn] at hlag
        have hp2 : 2 ≤ p := hp.two_le
        have hpos : 0 < Nat.card (Q ⧸ K) := Nat.card_pos
        nlinarith
      have hQquot_p : ∀ x : Q ⧸ K, x ^ p = 1 := by
        intro x
        induction x using QuotientGroup.induction_on with
        | H q =>
          change (QuotientGroup.mk' K q) ^ p = 1
          rw [← map_pow (QuotientGroup.mk' K), hQp q, map_one]
      have hIH : Nat.card ((Q ⧸ K) →* H) ≤ Nat.card (Q ⧸ K) :=
        ih (Nat.card (Q ⧸ K)) hQquot_lt (Q ⧸ K) H rfl hQquot_p hHp
      haveI : Finite (K →* H) := finite_hom
      haveI : Finite ((Q ⧸ K) →* H) := finite_hom
      haveI : Fintype (K →* H) := Fintype.ofFinite _
      haveI : Fintype ((Q ⧸ K) →* H) := Fintype.ofFinite _
      have hKH_le : Fintype.card (K →* H) ≤ p := by
        have hinj : Function.Injective (fun f : K →* H => f ⟨q0, Subgroup.mem_zpowers q0⟩) := by
          intro f1 f2 heq
          dsimp at heq
          ext ⟨x, hx⟩
          obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
          have hsub : (⟨q0 ^ k, Subgroup.mem_zpowers_iff.mpr ⟨k, rfl⟩⟩ : K) =
              (⟨q0, Subgroup.mem_zpowers q0⟩ : K) ^ k := by ext; simp
          rw [hsub, map_zpow, map_zpow, heq]
        calc Fintype.card (K →* H) ≤ Fintype.card H := Fintype.card_le_of_injective _ hinj
          _ = p := by rw [← Nat.card_eq_fintype_card, hHp]
      have hstep : Nat.card (Q →* H) ≤ Nat.card (K →* H) * Nat.card ((Q ⧸ K) →* H) := by
        refine card_le_mul_of_fiber_bound (fun f : Q →* H => f.comp K.subtype) _ ?_
        intro g
        by_cases hne : Nonempty {f : Q →* H // f.comp K.subtype = g}
        · obtain ⟨⟨f0, hf0_eq⟩⟩ := hne
          let toQuot : {f : Q →* H // f.comp K.subtype = g} → ((Q ⧸ K) →* H) := fun f =>
            QuotientGroup.lift K
              { toFun := fun q => f.1 q * (f0 q)⁻¹
                map_one' := by simp
                map_mul' := fun x y => by simp [mul_inv_rev]; ac_rfl }
              (fun q hq => by
                change f.1 q * (f0 q)⁻¹ = 1
                have h1 : f.1 q = g ⟨q, hq⟩ := DFunLike.congr_fun f.2 ⟨q, hq⟩
                have h2 : f0 q = g ⟨q, hq⟩ := DFunLike.congr_fun hf0_eq ⟨q, hq⟩
                rw [h1, h2, mul_inv_cancel])
          have hinj : Function.Injective toQuot := by
            intro f1 f2 heq
            ext q
            have h := DFunLike.congr_fun heq (QuotientGroup.mk q)
            dsimp [toQuot] at h
            exact mul_right_cancel h
          exact Nat.card_le_card_of_injective toQuot hinj
        · haveI : IsEmpty {f : Q →* H // f.comp K.subtype = g} := not_nonempty_iff.mp hne
          simp
      have hKH_le' : Nat.card (K →* H) ≤ p := by rwa [Nat.card_eq_fintype_card]
      calc Nat.card (Q →* H)
          ≤ Nat.card (K →* H) * Nat.card ((Q ⧸ K) →* H) := hstep
        _ ≤ p * Nat.card (Q ⧸ K) := Nat.mul_le_mul hKH_le' hIH
        _ = Nat.card Q := by rw [mul_comm, ← hKcard, hlag]

private lemma card_hom_to_prime_order {p : ℕ} (hp : p.Prime)
    (A H : Type*) [CommGroup A] [CommGroup H] [Finite A] [Finite H]
    (hHp : Nat.card H = p) :
    Nat.card (A →* H) ≤ Nat.card (powMonoidHom p : A →* A).ker := by
  haveI : Fintype H := Fintype.ofFinite H
  let R : Subgroup A := (powMonoidHom p : A →* A).range
  have hQcard : Nat.card (A ⧸ R) = Nat.card (powMonoidHom p : A →* A).ker := by
    have h1 : Nat.card R * Nat.card (A ⧸ R) = Nat.card A := Subgroup.card_mul_index R
    have h2 : Nat.card (powMonoidHom p : A →* A).ker * Nat.card (A ⧸ (powMonoidHom p : A →* A).ker) =
        Nat.card A := Subgroup.card_mul_index _
    have heq : Nat.card (A ⧸ (powMonoidHom p : A →* A).ker) = Nat.card R :=
      Nat.card_congr (QuotientGroup.quotientKerEquivRange (powMonoidHom p : A →* A)).toEquiv
    rw [heq] at h2
    have hRpos : 0 < Nat.card R := Nat.card_pos
    exact Nat.eq_of_mul_eq_mul_left hRpos (by linarith)
  have hQp : ∀ x : A ⧸ R, x ^ p = 1 := by
    intro x
    induction x using QuotientGroup.induction_on with
    | H a =>
      change (QuotientGroup.mk' R a) ^ p = 1
      rw [← map_pow (QuotientGroup.mk' R)]
      exact (QuotientGroup.eq_one_iff (a ^ p)).mpr ⟨a, rfl⟩
  have hinj : Function.Injective (fun f : A →* H =>
      QuotientGroup.lift R f (fun a ha => by
        obtain ⟨x, rfl⟩ := ha
        change f (x ^ p) = 1
        rw [map_pow, ← hHp, Nat.card_eq_fintype_card, pow_card_eq_one])) := by
    intro f1 f2 heq
    ext a
    exact DFunLike.congr_fun heq (QuotientGroup.mk a)
  haveI : Finite ((A ⧸ R) →* H) := finite_hom
  have hle1 : Nat.card (A →* H) ≤ Nat.card ((A ⧸ R) →* H) :=
    Nat.card_le_card_of_injective _ hinj
  have hle2 : Nat.card ((A ⧸ R) →* H) ≤ Nat.card (A ⧸ R) :=
    card_hom_elem_p_le hp (Nat.card (A ⧸ R)) (A ⧸ R) H rfl hQp hHp
  exact (hle1.trans hle2).trans_eq hQcard

private lemma card_hom_le_pow {p : ℕ} (hp : p.Prime) :
    ∀ m : ℕ, ∀ (A B : Type*) [CommGroup A] [CommGroup B] [Finite A] [Finite B],
      Nat.card B = p ^ m →
      Nat.card (A →* B) ≤ (Nat.card (powMonoidHom p : A →* A).ker) ^ m := by
  haveI : Fact p.Prime := ⟨hp⟩
  intro m
  induction m with
  | zero =>
    intro A B _ _ _ _ hB
    rw [pow_zero] at hB ⊢
    haveI : Fintype B := Fintype.ofFinite B
    have hB1 : Fintype.card B ≤ 1 := by rw [← Nat.card_eq_fintype_card, hB]
    haveI : Subsingleton B := Fintype.card_le_one_iff_subsingleton.mp hB1
    haveI : Finite (A →* B) := finite_hom
    haveI : Fintype (A →* B) := Fintype.ofFinite _
    haveI : Subsingleton (A →* B) := ⟨fun f g => by ext x; exact Subsingleton.elim _ _⟩
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_le_one_iff_subsingleton.mpr inferInstance
  | succ m ih =>
    intro A B _ _ _ _ hB
    haveI : Fintype B := Fintype.ofFinite B
    have hp_dvd : p ∣ Fintype.card B := by
      rw [← Nat.card_eq_fintype_card, hB, pow_succ]
      exact dvd_mul_left p _
    obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card p hp_dvd
    let H : Subgroup B := Subgroup.zpowers g
    have hHcard : Nat.card H = p := by
      rw [Nat.card_zpowers, hg]
    have hquot_card : Nat.card (B ⧸ H) = p ^ m := by
      have hlag : Nat.card H * Nat.card (B ⧸ H) = Nat.card B := Subgroup.card_mul_index H
      rw [hHcard, hB, pow_succ'] at hlag
      exact Nat.eq_of_mul_eq_mul_left hp.pos hlag
    have hker_eq : (QuotientGroup.mk' H).ker = H := QuotientGroup.ker_mk' H
    have hker_card : Nat.card (QuotientGroup.mk' H).ker = p := by
      rw [hker_eq, hHcard]
    have hstep := card_hom_le_mul_ker (A := A) (QuotientGroup.mk' H)
    have hIH := ih A (B ⧸ H) hquot_card
    have hprime := card_hom_to_prime_order hp A (QuotientGroup.mk' H).ker hker_card
    rw [pow_succ]
    exact hstep.trans (Nat.mul_le_mul hIH hprime)

private lemma card_surj_le_card_hom {A B : Type*} [CommGroup A] [CommGroup B] [Finite A] [Finite B] :
    Nat.card {f : A →* B // Function.Surjective f} ≤ Nat.card (A →* B) := by
  haveI : Finite (A →* B) := finite_hom
  exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective

private lemma prod_sub_le_pow (t p j : ℕ) :
    ((∏ i ∈ Finset.range j, (t - p ^ i) : ℕ) : ℝ) ≤ (t : ℝ) ^ j := by
  have hnat : ∏ i ∈ Finset.range j, (t - p ^ i) ≤ t ^ j := by
    calc ∏ i ∈ Finset.range j, (t - p ^ i)
        ≤ ∏ _i ∈ Finset.range j, t := Finset.prod_le_prod' fun _ _ => Nat.sub_le _ _
      _ = t ^ j := by rw [Finset.prod_const, Finset.card_range]
  exact_mod_cast hnat

theorem main :
    OMA.R_CohenLenstraHeuristics_cohen_lenstra_imaginary_quadratic_p_sylow_conjecture_R2_H1_R2.H3 := by
  intro p hpf _hp2 B hBfin hBp
  have hp : p.Prime := hpf.out
  obtain ⟨m, hm⟩ := hBp.exists_card_eq
  let b := Nat.log p (Nat.card (powMonoidHom p : B →* B).ker)
  let k := max m b + 1
  let K : ℝ := (2 * (p : ℝ) ^ k + 1) * ((2 * (p : ℝ) ^ k) ^ m + (2 * (p : ℝ) ^ k) ^ b)
  let C : ℝ := max K (4 * (2 : ℝ) ^ k)
  refine ⟨k, C, le_trans (by positivity) (le_max_right K _), ?_⟩
  intro A _ _
  let t := Nat.card (powMonoidHom p : A →* A).ker
  let E : ℕ → ℝ := fun j => ((∏ i ∈ Finset.range j, (t - p ^ i) : ℕ) : ℝ)
  have hsurj_le : (Nat.card {f : A →* B // Function.Surjective f} : ℝ) ≤ (t : ℝ) ^ m := by
    have h1 := card_surj_le_card_hom (A := A) (B := B)
    have h2 := card_hom_le_pow hp m A B hm
    exact_mod_cast h1.trans h2
  have hEb_le : E b ≤ (t : ℝ) ^ b := prod_sub_le_pow t p b
  have hEk_nonneg : 0 ≤ E k := Nat.cast_nonneg _
  have habs : |(Nat.card {f : A →* B // Function.Surjective f} : ℝ) - E b| ≤
      (t : ℝ) ^ m + (t : ℝ) ^ b := by
    have h1 : 0 ≤ (Nat.card {f : A →* B // Function.Surjective f} : ℝ) := Nat.cast_nonneg _
    have h2 : 0 ≤ E b := Nat.cast_nonneg _
    rw [abs_le]
    constructor <;> linarith
  by_cases ht : t < 2 * p ^ k
  · have htR : (t : ℝ) ≤ 2 * (p : ℝ) ^ k := by exact_mod_cast le_of_lt ht
    have hm_le : (t : ℝ) ^ m ≤ (2 * (p : ℝ) ^ k) ^ m := pow_le_pow_left₀ (Nat.cast_nonneg _) htR m
    have hb_le : (t : ℝ) ^ b ≤ (2 * (p : ℝ) ^ k) ^ b := pow_le_pow_left₀ (Nat.cast_nonneg _) htR b
    have h1 : ((t : ℝ) + 1) * |(Nat.card {f : A →* B // Function.Surjective f} : ℝ) - E b| ≤ K := by
      have hmul := mul_le_mul (by linarith : (t : ℝ) + 1 ≤ 2 * (p : ℝ) ^ k + 1)
        (habs.trans (add_le_add hm_le hb_le)) (abs_nonneg _) (by positivity)
      exact hmul
    have hK_le : K ≤ C := le_max_left _ _
    have hC_nonneg : 0 ≤ C := le_trans (by positivity) (le_max_right K _)
    nlinarith
  · push_neg at ht
    have hpk_pos : 1 ≤ p ^ k := Nat.one_le_pow k p hp.pos
    have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast (show 1 ≤ t by omega)
    have hEk_lo : ((t : ℝ) / 2) ^ k ≤ E k := by
      have hterm : ∀ i ∈ Finset.range k, (t : ℝ) / 2 ≤ ((t - p ^ i : ℕ) : ℝ) := by
        intro i hi
        rw [Finset.mem_range] at hi
        have hpi_le : p ^ i ≤ p ^ k := Nat.pow_le_pow_right hp.pos (le_of_lt hi)
        have h2pi : 2 * p ^ i ≤ t := by omega
        have hsub : (t - p ^ i : ℕ) + p ^ i = t := by omega
        have hcast : ((t - p ^ i : ℕ) : ℝ) + ((p ^ i : ℕ) : ℝ) = (t : ℝ) := by exact_mod_cast hsub
        have h2piR : 2 * ((p ^ i : ℕ) : ℝ) ≤ (t : ℝ) := by exact_mod_cast h2pi
        linarith
      calc ((t : ℝ) / 2) ^ k
          = ∏ _i ∈ Finset.range k, ((t : ℝ) / 2) := by rw [Finset.prod_const, Finset.card_range]
        _ ≤ ∏ i ∈ Finset.range k, ((t - p ^ i : ℕ) : ℝ) :=
            Finset.prod_le_prod (fun _ _ => by positivity) hterm
        _ = E k := by unfold E; push_cast; rfl
    have htm_le : (t : ℝ) * (t : ℝ) ^ m ≤ (t : ℝ) ^ k := by
      rw [← pow_succ']
      exact pow_le_pow_right₀ ht1 (by omega : m + 1 ≤ k)
    have htb_le : (t : ℝ) * (t : ℝ) ^ b ≤ (t : ℝ) ^ k := by
      rw [← pow_succ']
      exact pow_le_pow_right₀ ht1 (by omega : b + 1 ≤ k)
    have hlhs : ((t : ℝ) + 1) * |(Nat.card {f : A →* B // Function.Surjective f} : ℝ) - E b| ≤
        4 * (t : ℝ) ^ k := by
      have h1 := mul_le_mul (by linarith : (t : ℝ) + 1 ≤ 2 * (t : ℝ)) habs (abs_nonneg _) (by positivity)
      linarith
    have htk : (t : ℝ) ^ k ≤ (2 : ℝ) ^ k * E k := by
      rw [div_pow] at hEk_lo
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ k)).mp hEk_lo
      linarith
    have hC_ge : 4 * (2 : ℝ) ^ k ≤ C := le_max_right _ _
    have hC_nonneg : 0 ≤ C := le_trans (by positivity) hC_ge
    nlinarith

end OMA.P_CohenLenstra_R2_H1_R2_H3

theorem OMA.solution :
    OMA.R_CohenLenstraHeuristics_cohen_lenstra_imaginary_quadratic_p_sylow_conjecture_R2_H1_R2.H3 :=
  OMA.P_CohenLenstra_R2_H1_R2_H3.main
