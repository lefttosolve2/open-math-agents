import OMAStatements.S_mo_236372
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_236372.main := by
  intro G _ _ a b k hk ha hb hgen
  let f : Subgroup.zpowers a × Subgroup.zpowers b →* Abelianization G :=
    { toFun := fun p => Abelianization.of p.1.1 * Abelianization.of p.2.1
      map_one' := by simp
      map_mul' := fun p q => by
        change Abelianization.of (p.1.1 * q.1.1) * Abelianization.of (p.2.1 * q.2.1) = _
        simp only [map_mul]
        ac_rfl }
  have ha' : Abelianization.of a ∈ f.range :=
    ⟨(⟨a, Subgroup.mem_zpowers a⟩, 1), by simp [f]⟩
  have hb' : Abelianization.of b ∈ f.range :=
    ⟨(1, ⟨b, Subgroup.mem_zpowers b⟩), by simp [f]⟩
  have hs : Function.Surjective f := by
    apply MonoidHom.range_eq_top.mp
    have hle : Subgroup.closure ({a, b} : Set G) ≤ f.range.comap Abelianization.of := by
      rw [Subgroup.closure_le]
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · exact ha'
      · exact hb'
    rw [hgen] at hle
    apply top_unique
    intro y _
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (commutator G) y
    exact hle (Subgroup.mem_top x)
  constructor
  · simpa [Nat.card_prod, Nat.card_zpowers, ha, hb, pow_succ, Nat.mul_comm] using
      Subgroup.card_dvd_of_surjective f hs
  · have htwo : 2 ∣ 2 ^ k := dvd_pow_self 2 (by rintro rfl; norm_num at hk)
    have hpow (x : G) (hx : orderOf x ∣ 2 ^ k) : x ^ (2 ^ k) = 1 :=
      orderOf_dvd_iff_pow_eq_one.mp hx
    intro x
    obtain ⟨⟨p, q⟩, rfl⟩ := hs x
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp p.2
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp q.2
    change (Abelianization.of p.1 * Abelianization.of q.1) ^ (2 ^ k) = 1
    rw [mul_pow, ← map_pow, ← map_pow, ← hm, ← hn]
    rw [← zpow_natCast, ← zpow_mul, mul_comm m, zpow_mul, zpow_natCast,
      hpow a (ha.symm ▸ htwo), one_zpow, map_one]
    rw [← zpow_natCast, ← zpow_mul, mul_comm n, zpow_mul, zpow_natCast,
      hpow b (hb.symm ▸ dvd_refl _), one_zpow, map_one, one_mul]
