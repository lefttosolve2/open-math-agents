import OMAStatements.S_mo_237436
import Mathlib

-- Problem: mo-237436
-- Upstream: https://mathoverflow.net/questions/237436
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_237436.main := by
  intro R K G M V _ _ _ _ _ _ _ k I rho tau alpha phi chi i q j p red
    _ hi hq hi_eq hq_eq hphi hchi hj hjp hp hj_eq hp_eq hred hred_eq
  have hi_red (x : R) : red (i x) = k x • red (i 1) := by
    calc
      red (i x) = red (i (x • (1 : R))) := by simp
      _ = k x • red (i 1) := by rw [map_smul, map_smulₛₗ]
  have hpj (x : K) : p (j x) = 0 :=
    (hjp (j x)).2 ⟨x, rfl⟩
  obtain ⟨g, hgI, hg⟩ := hchi
  obtain ⟨m, hm⟩ := hred (j 1)
  have hdiff : q (rho g m - m) = 0 := by
    rw [map_sub, hq_eq, hphi g hgI, one_mul, sub_self]
  obtain ⟨x, hx⟩ := (hi (rho g m - m)).1 hdiff
  have heigen : k x • red (i 1) = j (chi g - 1) := by
    rw [← hi_red, hx, map_sub, hred_eq, hm, hj_eq, mul_one, map_sub]
  have hne : j (chi g - 1) ≠ 0 := by
    intro he
    have hz : chi g - 1 = 0 := hj (he.trans (map_zero j).symm)
    exact hg (sub_eq_zero.mp hz)
  have hkx : k x ≠ 0 := by
    intro hz
    exact hne (by simpa [hz] using heigen.symm)
  have hline : red (i 1) ≠ 0 := by
    intro hz
    exact hne (by simpa [hz] using heigen.symm)
  have hker : p (red (i 1)) = 0 := by
    have he := congrArg p heigen
    rw [map_smul, smul_eq_mul, hpj] at he
    exact (mul_eq_zero.mp he).resolve_left hkx
  obtain ⟨a, ha⟩ := (hjp (red (i 1))).1 hker
  have ha0 : a ≠ 0 := by
    intro hz
    exact hline (by simpa [hz] using ha.symm)
  have hfirst (y : R) : red (i y) = j (a * k y) := by
    rw [hi_red, ← ha, ← map_smul, smul_eq_mul, mul_comm (k y) a]
  obtain ⟨e, he⟩ := hq 1
  have hsecond (n : M) : p (red n) = p (red e) * k (q n) := by
    have hn : q (n - q n • e) = 0 := by
      rw [map_sub, map_smul, he, smul_eq_mul, mul_one, sub_self]
    obtain ⟨y, hy⟩ := (hi (n - q n • e)).1 hn
    have hsplit : i y + q n • e = n := by rw [hy, sub_add_cancel]
    calc
      p (red n) = p (red (i y + q n • e)) := by rw [hsplit]
      _ = p (red e) * k (q n) := by
        rw [map_add, map_add, hfirst, hpj, zero_add, map_smulₛₗ, map_smul,
          smul_eq_mul, mul_comm (k (q n))]
  have hb0 : p (red e) ≠ 0 := by
    obtain ⟨v, hv⟩ := hp 1
    obtain ⟨n, hn⟩ := hred v
    intro hz
    have hone : (1 : K) = 0 := by simpa [hn, hv, hz] using hsecond n
    exact one_ne_zero hone
  refine ⟨?_, ?_, a, p (red e), ha0, hb0, hfirst, hsecond⟩
  · intro t
    have ht := hred_eq t (i 1)
    rw [hi_eq, mul_one, hfirst, hfirst, map_one, mul_one, hj_eq] at ht
    exact mul_left_cancel₀ ha0 ((hj ht).trans (mul_comm (chi t) a))
  · intro t
    have ht := congrArg p (hred_eq t e)
    change p (red (rho t e)) = p (tau t (red e)) at ht
    rw [hsecond (rho t e), hq_eq, he, mul_one, hp_eq] at ht
    apply mul_left_cancel₀ hb0
    simpa only [mul_one] using ht
