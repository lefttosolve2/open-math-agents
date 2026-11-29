import OMAStatements.S_mo_338238

open OMA.S_mo_338238

namespace OMA.S_mo_338238.Aux

theorem key (r : ℝ) (x y : ℝ) (h0 : 0 < x ^ 2 + y ^ 2) (h1 : x ^ 2 + y ^ 2 < r ^ 2) :
    let k := Real.sqrt (r ^ 2 - x ^ 2 - y ^ 2) / Real.sqrt (x ^ 2 + y ^ 2)
    k ^ 2 * (x ^ 2 + y ^ 2) = r ^ 2 - x ^ 2 - y ^ 2 := by
  intro k
  have hs : 0 < Real.sqrt (x ^ 2 + y ^ 2) := Real.sqrt_pos.2 h0
  have e1 : Real.sqrt (x ^ 2 + y ^ 2) ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt h0.le
  have e2 : Real.sqrt (r ^ 2 - x ^ 2 - y ^ 2) ^ 2 = r ^ 2 - x ^ 2 - y ^ 2 :=
    Real.sq_sqrt (by linarith)
  simp only [k]
  rw [div_pow, e1, e2]
  field_simp

end OMA.S_mo_338238.Aux

theorem OMA.solution : type_of% @OMA.S_mo_338238.main := by
  intro r v h0 h1
  obtain ⟨x, y⟩ := v
  simp only at h0 h1
  have hk := OMA.S_mo_338238.Aux.key r x y h0 h1
  set k := Real.sqrt (r ^ 2 - x ^ 2 - y ^ 2) / Real.sqrt (x ^ 2 + y ^ 2) with hkdef
  have hs : 0 < Real.sqrt (x ^ 2 + y ^ 2) := Real.sqrt_pos.2 h0
  have hkpos : 0 < k := by
    rw [hkdef]; apply div_pos _ hs; exact Real.sqrt_pos.2 (by linarith)
  have hf : f r (x, y) = (k * (-y), k * x) := rfl
  have hn : (k * (-y)) ^ 2 + (k * x) ^ 2 = r ^ 2 - x ^ 2 - y ^ 2 := by nlinarith [hk]
  refine ⟨?_, ?_, ?_⟩
  · rw [hf]; simp only; ring
  · rw [hf]; simp only; nlinarith [hn]
  · rw [hf]
    have h2 : f r (k * (-y), k * x) =
        (Real.sqrt (r ^ 2 - (k * (-y)) ^ 2 - (k * x) ^ 2) / Real.sqrt ((k * (-y)) ^ 2 + (k * x) ^ 2) * (-(k * x)),
         Real.sqrt (r ^ 2 - (k * (-y)) ^ 2 - (k * x) ^ 2) / Real.sqrt ((k * (-y)) ^ 2 + (k * x) ^ 2) * (k * (-y))) := rfl
    rw [h2]
    have a1 : r ^ 2 - (k * (-y)) ^ 2 - (k * x) ^ 2 = x ^ 2 + y ^ 2 := by nlinarith [hn]
    have a2 : (k * (-y)) ^ 2 + (k * x) ^ 2 = r ^ 2 - x ^ 2 - y ^ 2 := hn
    rw [a1, a2]
    have hk' : k = Real.sqrt (r ^ 2 - x ^ 2 - y ^ 2) / Real.sqrt (x ^ 2 + y ^ 2) := rfl
    have ht : 0 < Real.sqrt (r ^ 2 - x ^ 2 - y ^ 2) := Real.sqrt_pos.2 (by linarith)
    have hq : Real.sqrt (x ^ 2 + y ^ 2) / Real.sqrt (r ^ 2 - x ^ 2 - y ^ 2) * k = 1 := by
      rw [hk']; field_simp
    ext
    · simp only
      linear_combination (-x) * hq
    · simp only
      linear_combination (-y) * hq
