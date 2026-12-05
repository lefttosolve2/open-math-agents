import OMAStatements.S_mo_359442

open OMA.S_mo_359442
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_359442.main := by
  intro F _ _ W V _ _ P Q p hp f g _ _ hinj hdet
  have hdiv (a b : ℤ) (h : a • P + b • Q = 0) : (p : ℤ) ∣ a ∧ (p : ℤ) ∣ b := by
    have hf : (a : ZMod p) * f P + (b : ZMod p) * f Q = 0 := by
      simpa [map_add, map_zsmul, zsmul_eq_mul] using congrArg f h
    have hg : (a : ZMod p) * g P + (b : ZMod p) * g Q = 0 := by
      simpa [map_add, map_zsmul, zsmul_eq_mul] using congrArg g h
    have ha : (a : ZMod p) * (f P * g Q - f Q * g P) = 0 := by
      linear_combination g Q * hf - f Q * hg
    have hb : (b : ZMod p) * (f P * g Q - f Q * g P) = 0 := by
      linear_combination f P * hg - g P * hf
    exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd a p).1
      ((mul_eq_zero.mp ha).resolve_right hdet),
      (ZMod.intCast_zmod_eq_zero_iff_dvd b p).1 ((mul_eq_zero.mp hb).resolve_right hdet)⟩
  have hall (n : ℕ) (a b : ℤ) (h : a • P + b • Q = 0) :
      (p : ℤ) ^ n ∣ a ∧ (p : ℤ) ^ n ∣ b := by
    induction n generalizing a b with
    | zero => simp
    | succ n ih =>
      obtain ⟨⟨a', rfl⟩, ⟨b', rfl⟩⟩ := hdiv a b h
      have h' : a' • P + b' • Q = 0 := by
        apply hinj
        change (p : ℤ) • (a' • P + b' • Q) = (p : ℤ) • (0 : V.toAffine.Point)
        rw [zsmul_add, ← mul_zsmul, ← mul_zsmul, zsmul_zero]
        exact h
      obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := ih a' b' h'
      exact ⟨⟨u, by rw [hu, pow_succ']; ring⟩, ⟨v, by rw [hv, pow_succ']; ring⟩⟩
  intro a b h
  have vanish (z : ℤ) (hz : ∀ n : ℕ, (p : ℤ) ^ n ∣ z) : z = 0 := by
    apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (hz z.natAbs)
    simpa using Nat.lt_pow_self (n := z.natAbs) hp.out.one_lt
  exact ⟨vanish a (fun n => (hall n a b h).1), vanish b (fun n => (hall n a b h).2)⟩
