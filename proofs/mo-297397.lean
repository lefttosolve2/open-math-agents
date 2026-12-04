import OMAStatements.S_mo_297397
import Mathlib

open Finset ArithmeticFunction OMA.S_mo_297397

theorem OMA.solution : type_of% @OMA.S_mo_297397.main := by
  intro N hN
  let U := Ioc 0 N
  have hs :
      ∑ n ∈ U, ∑ k ∈ Ioc 0 (N / n), moebius k =
        ∑ m ∈ U, ∑ k ∈ m.divisors, moebius k := by
    rw [← sum_sigma U (fun n => Ioc 0 (N / n)) (fun p => moebius p.2),
      ← sum_sigma U Nat.divisors (fun p => moebius p.2)]
    refine sum_bij (fun p _ => ⟨p.1 * p.2, p.2⟩) ?_ ?_ ?_ ?_
    · rintro ⟨n,k⟩ hp
      obtain ⟨hn,hk⟩ := mem_sigma.mp hp
      obtain ⟨hnp, hnN⟩ := mem_Ioc.mp hn
      obtain ⟨hkp, hkN⟩ := mem_Ioc.mp hk
      have hpos : 0 < n * k := Nat.mul_pos hnp hkp
      have hle : n * k ≤ N := by
        rw [mul_comm]
        exact (Nat.le_div_iff_mul_le hnp).mp hkN
      exact mem_sigma.mpr ⟨mem_Ioc.mpr ⟨hpos, hle⟩,
        Nat.mem_divisors.mpr ⟨dvd_mul_left _ _, hpos.ne'⟩⟩
    · rintro ⟨n,k⟩ hp ⟨n',k'⟩ hp' he
      have hk : k = k' := congrArg Sigma.snd he
      subst k'
      have hh := congrArg Sigma.fst he
      have hkpos := (mem_Ioc.mp (mem_sigma.mp hp).2).1
      have hn : n = n' := (mul_right_cancel₀ hkpos.ne' hh)
      subst n'
      rfl
    · rintro ⟨m,k⟩ hp
      obtain ⟨hm,hk⟩ := mem_sigma.mp hp
      obtain ⟨hmp, hmN⟩ := mem_Ioc.mp hm
      change 0 < m at hmp
      change m ≤ N at hmN
      obtain ⟨n, hn⟩ := (Nat.mem_divisors.mp hk).1
      have hnp : 0 < n := by
        by_contra! h
        have hz : n = 0 := by omega
        simp [hz] at hn
        omega
      have hkp : 0 < k := by
        by_contra! h
        have hz : k = 0 := by omega
        simp [hz] at hn
        omega
      have he : n * k = m := by simpa [mul_comm] using hn.symm
      have hnN : n ≤ N := le_trans (Nat.le_mul_of_pos_right _ hkp) (he ▸ hmN)
      have hkN : k ≤ N / n := (Nat.le_div_iff_mul_le hnp).mpr (by rw [mul_comm k n, he]; exact hmN)
      exact ⟨⟨n,k⟩, mem_sigma.mpr ⟨mem_Ioc.mpr ⟨hnp,hnN⟩, mem_Ioc.mpr ⟨hkp,hkN⟩⟩,
        by simp [he]⟩
    · intro p hp
      rfl
  have hμ (m : ℕ) : ∑ k ∈ m.divisors, moebius k = if m = 1 then 1 else 0 := by
    rw [← coe_mul_zeta_apply, moebius_mul_coe_zeta, ArithmeticFunction.one_apply]
  change ∑ n ∈ U, ∑ k ∈ Ioc 0 (N / n), moebius k = 1
  rw [hs]
  simp [hμ, U, hN]
