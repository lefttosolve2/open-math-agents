import OMAStatements.S_mo_271194
import Mathlib

namespace OMA.W263_271194

theorem fiber_sum_zero {ι : Type} [Fintype ι] [DecidableEq ι] (e ρ : ι → ℂ)
    (h : ∀ k : ℕ, ∑ i, e i * ρ i ^ k = 0) (i0 : ι) :
    ∑ i ∈ Finset.univ.filter (fun i => ρ i = ρ i0), e i = 0 := by
  classical
  have hli : LinearIndependent ℂ
      (fun x : ℂ => ((powersHom ℂ x : Multiplicative ℕ →* ℂ) : Multiplicative ℕ → ℂ)) :=
    (linearIndependent_monoidHom (Multiplicative ℕ) ℂ).comp _ (powersHom ℂ).injective
  rw [linearIndependent_iff'] at hli
  have key := hli (Finset.univ.image ρ)
    (fun x => ∑ i ∈ Finset.univ.filter (fun i => ρ i = x), e i)
  have hsum : (∑ x ∈ Finset.univ.image ρ,
      (∑ i ∈ Finset.univ.filter (fun i => ρ i = x), e i) •
        ((powersHom ℂ x : Multiplicative ℕ →* ℂ) : Multiplicative ℕ → ℂ)) = 0 := by
    funext k
    simp only [Finset.sum_apply, Pi.smul_apply, powersHom_apply, smul_eq_mul, Pi.zero_apply]
    rw [← h k.toAdd]
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ.image ρ)
      (g := ρ) (fun i _ => Finset.mem_image_of_mem ρ (Finset.mem_univ i))]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [(Finset.mem_filter.1 hi).2]
  exact key hsum (ρ i0) (Finset.mem_image_of_mem ρ (Finset.mem_univ i0))

end OMA.W263_271194

open OMA.W263_271194 in
theorem OMA.solution : type_of% @OMA.S_mo_271194.main := by
  classical
  intro t c r _ _ j hj s hs
  have hne : ∀ m : ℕ, (fun i => r i ^ m) ≠ 0 :=
    fun m h => (pow_ne_zero m hj) (congrFun h j)
  let F : ℕ → Projectivization ℂ (Fin (t + 1) → ℂ) :=
    fun m => Projectivization.mk ℂ (fun i => r i ^ m) (hne m)
  let N : ℕ := ∑ p ∈ s, (p.1 + p.2)
  have hN : ∀ p ∈ s, p.1 + p.2 ≤ N := fun p hp =>
    Finset.single_le_sum (f := fun p : ℕ × ℕ => p.1 + p.2) (fun _ _ => Nat.zero_le _) hp
  apply ((Set.finite_Iic N).image F).subset
  rintro P ⟨n, d, hd, hdn, hz, hnd, rfl⟩
  have hn : n ∈ {n | OMA.S_mo_271194.recurrence c r n = 0} := hz
  rw [hs] at hn
  simp only [Set.mem_iUnion, Set.mem_range, Finset.mem_coe] at hn
  obtain ⟨p, hp, k, hk⟩ := hn
  have hpN := hN p hp
  have hpow : ∀ i, (r i ^ (n / d)) ^ d = r i ^ n := by
    intro i; rw [← pow_mul, Nat.div_mul_cancel hdn]
  rcases Nat.eq_zero_or_pos p.2 with h0 | hb
  · refine ⟨n / d, ?_, rfl⟩
    have : n = p.1 := by rw [← hk, h0]; simp
    simp only [Set.mem_Iic]
    calc n / d ≤ n := Nat.div_le_self _ _
      _ ≤ N := by omega
  · -- all r i ^ b coincide
    set a := p.1
    set b := p.2
    have hall : ∀ k' : ℕ, ∑ i, (c i * r i ^ a) * (r i ^ b) ^ k' = 0 := by
      intro k'
      have hm : a + b * k' ∈ {n | OMA.S_mo_271194.recurrence c r n = 0} := by
        rw [hs]
        simp only [Set.mem_iUnion, Set.mem_range, Finset.mem_coe]
        exact ⟨p, hp, k', rfl⟩
      have hm' : ∑ i, c i * r i ^ (a + b * k') = 0 := hm
      rw [← hm']
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [pow_add, pow_mul]; ring
    have heq : ∀ i, r i ^ b = r j ^ b := by
      by_contra hcon
      push Not at hcon
      obtain ⟨i1, hi1⟩ := hcon
      have hz0 := fiber_sum_zero (fun i => c i * r i ^ a) (fun i => r i ^ b) hall j
      have hA := hnd (Finset.univ.filter (fun i => r i ^ b = r j ^ b))
        ⟨j, by simp⟩ (by
          intro hu
          have : i1 ∈ Finset.univ.filter (fun i => r i ^ b = r j ^ b) := by
            rw [hu]; exact Finset.mem_univ _
          exact hi1 (Finset.mem_filter.1 this).2)
      apply hA
      calc ∑ i ∈ Finset.univ.filter (fun i => r i ^ b = r j ^ b), c i * (r i ^ (n / d)) ^ d
          = ∑ i ∈ Finset.univ.filter (fun i => r i ^ b = r j ^ b),
              (c i * r i ^ a) * (r j ^ b) ^ k := by
            refine Finset.sum_congr rfl (fun i hi => ?_)
            rw [hpow i, ← hk, pow_add, pow_mul, (Finset.mem_filter.1 hi).2]; ring
        _ = (∑ i ∈ Finset.univ.filter (fun i => r i ^ b = r j ^ b), c i * r i ^ a)
              * (r j ^ b) ^ k := by rw [Finset.sum_mul]
        _ = 0 := by rw [hz0, zero_mul]
    refine ⟨(n / d) % b, ?_, ?_⟩
    · simp only [Set.mem_Iic]
      have := Nat.mod_lt (n / d) hb
      omega
    · show Projectivization.mk ℂ _ _ = Projectivization.mk ℂ _ _
      rw [eq_comm, Projectivization.mk_eq_mk_iff']
      refine ⟨(r j ^ b) ^ ((n / d) / b), ?_⟩
      funext i
      simp only [Pi.smul_apply, smul_eq_mul]
      conv_rhs => rw [← Nat.mod_add_div (n / d) b]
      rw [pow_add, pow_mul, heq i]; ring
