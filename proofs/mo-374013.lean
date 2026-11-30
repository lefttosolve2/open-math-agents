import OMAStatements.S_mo_374013

open Submodule

namespace OMA.P_mo_374013

lemma isArtinianRing_quotient_maximalIdeal_pow (R : Type*) [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] (t : ℕ) :
    IsArtinianRing (R ⧸ (IsLocalRing.maximalIdeal R ^ t)) := by
  rw [isArtinianRing_iff_krullDimLE_zero, Ring.krullDimLE_zero_iff]
  intro p hp
  have hcomap_prime : (p.comap (Ideal.Quotient.mk (IsLocalRing.maximalIdeal R ^ t))).IsPrime :=
    Ideal.comap_isPrime _ p
  have hle : IsLocalRing.maximalIdeal R ^ t ≤
      p.comap (Ideal.Quotient.mk (IsLocalRing.maximalIdeal R ^ t)) := by
    intro x hx
    change Ideal.Quotient.mk (IsLocalRing.maximalIdeal R ^ t) x ∈ p
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx]
    exact p.zero_mem
  have hm_le : IsLocalRing.maximalIdeal R ≤
      p.comap (Ideal.Quotient.mk (IsLocalRing.maximalIdeal R ^ t)) :=
    hcomap_prime.le_of_pow_le hle
  have hcomap_max :
      (p.comap (Ideal.Quotient.mk (IsLocalRing.maximalIdeal R ^ t))).IsMaximal := by
    have heq := (IsLocalRing.maximalIdeal.isMaximal R).eq_of_le hcomap_prime.ne_top hm_le
    rw [← heq]
    exact IsLocalRing.maximalIdeal.isMaximal R
  rw [Ideal.isMaximal_def]
  refine ⟨hp.ne_top, fun J hJ => ?_⟩
  obtain ⟨x, hxJ, hxp⟩ := SetLike.exists_of_lt hJ
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
  have hJcomap : p.comap (Ideal.Quotient.mk (IsLocalRing.maximalIdeal R ^ t)) <
      J.comap (Ideal.Quotient.mk (IsLocalRing.maximalIdeal R ^ t)) :=
    lt_of_le_of_ne (Ideal.comap_mono hJ.le) fun heq => by
      have hrJ : r ∈ J.comap (Ideal.Quotient.mk (IsLocalRing.maximalIdeal R ^ t)) := hxJ
      rw [← heq] at hrJ
      exact hxp hrJ
  have htop : J.comap (Ideal.Quotient.mk (IsLocalRing.maximalIdeal R ^ t)) = ⊤ :=
    hcomap_max.1.2 _ hJcomap
  have h1 : (1 : R) ∈ J.comap (Ideal.Quotient.mk (IsLocalRing.maximalIdeal R ^ t)) := by
    rw [htop]
    trivial
  exact (Ideal.eq_top_iff_one J).mpr (by simpa using h1)

lemma exists_stabilize {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (I : ℕ → Ideal R) (hI_anti : Antitone I) (t : ℕ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ j ≥ n, ∀ x ∈ I n,
      ∃ y ∈ I j, x - y ∈ IsLocalRing.maximalIdeal R ^ t := by
  let m := IsLocalRing.maximalIdeal R
  have : IsArtinianRing (R ⧸ (m ^ t)) := isArtinianRing_quotient_maximalIdeal_pow R t
  let f : ℕ →o (Ideal (R ⧸ (m ^ t)))ᵒᵈ :=
    { toFun := fun n => OrderDual.toDual ((I n).map (Ideal.Quotient.mk (m ^ t)))
      monotone' := fun a b hab => Ideal.map_mono (hI_anti hab) }
  obtain ⟨n₀, hn₀⟩ := IsArtinian.monotone_stabilizes f
  refine ⟨n₀, fun n hn j hj x hx => ?_⟩
  have hEq : (I n).map (Ideal.Quotient.mk (m ^ t)) = (I j).map (Ideal.Quotient.mk (m ^ t)) := by
    have h1 : f n₀ = f n := hn₀ n hn
    have h2 : f n₀ = f j := hn₀ j (hn.trans hj)
    have h3 : f n = f j := h1.symm.trans h2
    exact congrArg OrderDual.ofDual h3
  have hx_map : Ideal.Quotient.mk (m ^ t) x ∈ (I j).map (Ideal.Quotient.mk (m ^ t)) := by
    rw [← hEq]
    exact Ideal.mem_map_of_mem _ hx
  obtain ⟨y, hy, hyx⟩ :=
    (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp hx_map
  refine ⟨y, hy, ?_⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hyx, sub_self]

end OMA.P_mo_374013

theorem OMA.solution : type_of% @OMA.S_mo_374013.main := by
  intro R _ _ _ _ I hI_anti _ hI_pow k
  let m := IsLocalRing.maximalIdeal R
  let n₀ : ℕ → ℕ := fun t => Classical.choose (OMA.P_mo_374013.exists_stabilize I hI_anti t)
  have hn₀ : ∀ t, ∀ n ≥ n₀ t, ∀ j ≥ n, ∀ x ∈ I n, ∃ y ∈ I j, x - y ∈ m ^ t :=
    fun t => Classical.choose_spec (OMA.P_mo_374013.exists_stabilize I hI_anti t)
  let N : ℕ → ℕ := Nat.rec (n₀ 0) (fun t prev => max (prev + 1) (n₀ (t + 1)))
  have hN_ge : ∀ t, n₀ t ≤ N t := by
    intro t
    cases t with
    | zero => exact le_rfl
    | succ t => exact le_max_right _ _
  have hN_strict : StrictMono N := strictMono_nat_of_lt_succ fun t =>
    Nat.lt_of_lt_of_le (Nat.lt_succ_self (N t)) (le_max_left _ _)
  have hN_step : ∀ t, ∀ j ≥ N t, ∀ x ∈ I (N t), ∃ y ∈ I j, x - y ∈ m ^ t :=
    fun t => hn₀ t (N t) (hN_ge t)
  refine ⟨N k, fun x hx => ?_⟩
  let step : ∀ r : ℕ, (a : { a : R // a ∈ I (N (k + r)) }) →
      { b : R // b ∈ I (N (k + (r + 1))) ∧ a.1 - b ∈ m ^ (k + r) } :=
    fun r a =>
      have hle : N (k + r) ≤ N (k + (r + 1)) := hN_strict.monotone (Nat.le_succ _)
      let hex := hN_step (k + r) (N (k + (r + 1))) hle a.1 a.2
      ⟨Classical.choose hex, Classical.choose_spec hex⟩
  let seq : (r : ℕ) → { a : R // a ∈ I (N (k + r)) } :=
    Nat.rec ⟨x, hx⟩ fun r prev => ⟨(step r prev).1, (step r prev).2.1⟩
  have hseq_diff : ∀ r : ℕ, (seq r).1 - (seq (r + 1)).1 ∈ m ^ (k + r) :=
    fun r => (step r (seq r)).2.2
  let f : ℕ → R := fun t => if h : k ≤ t then (seq (t - k)).1 else x
  have hf_le : ∀ t ≤ k, f t = x := by
    intro t ht
    by_cases hkt : k ≤ t
    · have hEq : t = k := le_antisymm ht hkt
      subst hEq
      dsimp only [f]
      rw [dif_pos hkt]
      generalize hsub : t - t = r
      have hr : r = 0 := by omega
      subst hr
      rfl
    · simp [f, hkt]
  have hf_ge : ∀ t, k ≤ t → f t = (seq (t - k)).1 := fun t ht => dif_pos ht
  have hf_step : ∀ t : ℕ, f t - f (t + 1) ∈ m ^ t := by
    intro t
    by_cases hkt : k ≤ t
    · rw [hf_ge t hkt, hf_ge (t + 1) (le_trans hkt (Nat.le_succ t))]
      have hsub : t + 1 - k = (t - k) + 1 := Nat.sub_add_comm hkt
      rw [hsub]
      have hadd : k + (t - k) = t := Nat.add_sub_of_le hkt
      simpa [hadd] using hseq_diff (t - k)
    · have hle1 : t ≤ k := le_of_not_ge hkt
      have hle2 : t + 1 ≤ k := Nat.succ_le_of_lt (lt_of_not_ge hkt)
      rw [hf_le t hle1, hf_le (t + 1) hle2, sub_self]
      exact (m ^ t).zero_mem
  have hf_cauchy : ∀ {a b : ℕ}, a ≤ b → f a - f b ∈ m ^ a := by
    intro a b hab
    induction b, hab using Nat.le_induction with
    | base =>
      rw [sub_self]
      exact (m ^ a).zero_mem
    | succ b hab ih =>
      have h1 : f b - f (b + 1) ∈ m ^ a :=
        Ideal.pow_le_pow_right hab (hf_step b)
      have h2 : f a - f (b + 1) = (f a - f b) + (f b - f (b + 1)) := by ring
      rw [h2]
      exact (m ^ a).add_mem ih h1
  have hsmul : ∀ t : ℕ, (m ^ t • ⊤ : Submodule R R) = m ^ t := by
    intro t
    rw [smul_eq_mul, Ideal.mul_top]
  obtain ⟨L, hL⟩ := IsPrecomplete.prec (inferInstance : IsPrecomplete m R) (f := f) (fun {a b} hab => by
    rw [SModEq.sub_mem, hsmul]
    exact hf_cauchy hab)
  have hL_diff : ∀ t : ℕ, f t - L ∈ m ^ t := fun t => by
    have ht := hL t
    rwa [SModEq.sub_mem, hsmul] at ht
  have hxL : x - L ∈ m ^ k := by
    have hk := hL_diff k
    rwa [hf_le k le_rfl] at hk
  have hL_mem : L ∈ ⨅ j, I j := by
    rw [Ideal.mem_iInf]
    intro j
    let t := max k (j + 1)
    have hkt : k ≤ t := le_max_left k (j + 1)
    have hjt : j + 1 ≤ t := le_max_right k (j + 1)
    have hft_mem : f t ∈ I (N t) := by
      rw [hf_ge t hkt]
      have hadd : k + (t - k) = t := Nat.add_sub_of_le hkt
      simpa [hadd] using (seq (t - k)).2
    have hft_Ij : f t ∈ I j :=
      hI_anti (le_trans (le_trans (Nat.le_succ j) hjt) (hN_strict.id_le t)) hft_mem
    have hdiff_Ij : f t - L ∈ I j :=
      hI_pow j (Ideal.pow_le_pow_right hjt (hL_diff t))
    have hEq : L = f t - (f t - L) := by ring
    rw [hEq]
    exact (I j).sub_mem hft_Ij hdiff_Ij
  have hEq : x = (x - L) + L := by ring
  rw [hEq]
  exact Submodule.add_mem_sup hxL hL_mem
