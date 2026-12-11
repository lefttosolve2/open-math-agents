import OMAStatements.S_mo_319437

open OMA.S_mo_319437

theorem OMA.solution : type_of% @OMA.S_mo_319437.main := by
  intro K _ _
  have h3 : (3 : K) = 0 := CharP.cast_eq_zero K 3
  have h2_ne : (2 : K) ≠ 0 := by
    intro h
    have h1 : (1 : K) = 0 := by linear_combination h3 - h
    exact one_ne_zero h1
  have hcube : ∀ x y : K, x ^ 3 - y ^ 3 = (x - y) ^ 3 := fun x y => by
    linear_combination (x ^ 2 * y - x * y ^ 2) * h3
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨⟨1, 0, 1⟩, ?_⟩
    refine ⟨one_ne_zero, ?_, ?_, ?_, ?_⟩
    · simp [A]
    · simp only [h, B, A, c]
      simp [h2_ne]
    · simp only [U, h, B, A, c]
      have : (1 - 0 : K)⁻¹ + -(2 * (1 - 0)⁻¹ * (1 ^ 3 - 0 ^ 3 * 1) + 1 - 1) / (1 ^ 3 - 0 ^ 3 * 1 ^ 2) = -1 := by
        simp; ring
      rw [this]; exact neg_ne_zero.mpr one_ne_zero
    · simp only [V, h, B, A, c]
      have : (1 - 0 : K)⁻¹ + 1 * (-(2 * (1 - 0)⁻¹ * (1 ^ 3 - 0 ^ 3 * 1) + 1 - 1) / (1 ^ 3 - 0 ^ 3 * 1 ^ 2)) = -1 := by
        simp; ring
      rw [this]; exact neg_ne_zero.mpr one_ne_zero
  · intro q ⟨hab, hA, hh, hU, hV⟩
    have hab_sub : q.a - q.b ≠ 0 := sub_ne_zero.mpr hab
    have h1_model : (Y q) ^ 2 - (Y q - U q) ^ 2 = (q.a * U q) ^ 3 - q.a * U q := by
      dsimp only [Y]
      field_simp [h2_ne]
      ring
    have h2_model : (Y q) ^ 2 - (Y q - V q) ^ 2 = (q.b * V q) ^ 3 - q.b * V q := by
      have hquad : A q * (h q) ^ 2 + B q * h q = 0 := by
        dsimp only [h]
        field_simp [hA]
        ring
      have hconst : (q.a ^ 3 - q.b ^ 3) * (c q) ^ 2 = q.a - q.b := by
        dsimp only [c]
        rw [hcube q.a q.b]
        field_simp [hab_sub]
      have hdiff : (q.a ^ 3 * (U q) ^ 2 + U q - q.a) - (q.b ^ 3 * (V q) ^ 2 + V q - q.b) =
          A q * (h q) ^ 2 + B q * h q := by
        dsimp only [U, V, A, B]
        linear_combination hconst
      have hrel : (q.a ^ 3 * (U q) ^ 2 + U q - q.a) * V q - (V q) ^ 2 =
          (q.b * V q) ^ 3 - q.b * V q := by
        linear_combination V q * hdiff + V q * hquad
      dsimp only [Y]
      have hLHS : ((q.a ^ 3 * (U q) ^ 2 + U q - q.a) / 2) ^ 2 -
          ((q.a ^ 3 * (U q) ^ 2 + U q - q.a) / 2 - V q) ^ 2 =
          (q.a ^ 3 * (U q) ^ 2 + U q - q.a) * V q - (V q) ^ 2 := by
        field_simp [h2_ne]
        ring
      rw [hLHS, hrel]
    have hmodel : Model (forward q) := ⟨h1_model, h2_model⟩
    have hu_eq : u (forward q) = U q := by simp [u, forward]
    have hv_eq : v (forward q) = V q := by simp [v, forward]
    have halpha : alpha (forward q) = q.a := by
      dsimp only [alpha]
      rw [hu_eq]
      dsimp only [forward]
      field_simp [hU]
    have hbeta : beta (forward q) = q.b := by
      dsimp only [beta]
      rw [hv_eq]
      dsimp only [forward]
      field_simp [hV]
    have hgamma : gamma (forward q) = c q := by
      simp only [gamma, halpha, hbeta, c]
    have hinv : inverse (forward q) = q := by
      cases q with
      | mk a b w =>
        simp only [inverse, halpha, hbeta, hv_eq, hu_eq, hgamma, V, U]
        congr 1
        have hsub1 : c ⟨a, b, w⟩ + w * h ⟨a, b, w⟩ - c ⟨a, b, w⟩ = w * h ⟨a, b, w⟩ := by ring
        have hsub2 : c ⟨a, b, w⟩ + h ⟨a, b, w⟩ - c ⟨a, b, w⟩ = h ⟨a, b, w⟩ := by ring
        rw [hsub1, hsub2]
        field_simp [hh]
    have hreg : regular (forward q) := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [hu_eq]; exact hU
      · rw [hv_eq]; exact hV
      · rw [halpha, hbeta]; exact hab
      · rw [hu_eq, hgamma]; dsimp only [U]; intro heq
        exact hh (by linear_combination heq)
      · rw [hinv]; exact hA
    exact ⟨hmodel, hreg, hinv⟩
  · intro p ⟨hm1, hm2⟩ ⟨hu, hv, hab, hug, hAinv⟩
    have h1_u : (2 * p.y - u p) * u p = (alpha p * u p) ^ 3 - alpha p * u p := by
      have ht : p.t = alpha p * u p := by dsimp only [alpha]; field_simp [hu]
      have hz : p.z = p.y - u p := by dsimp only [u]; ring
      rw [← ht]
      have hlhs : (2 * p.y - u p) * u p = p.y ^ 2 - p.z ^ 2 := by rw [hz]; ring
      rw [hlhs, hm1]
    have h2y : 2 * p.y = (alpha p) ^ 3 * (u p) ^ 2 + u p - alpha p := by
      have : (2 * p.y - ((alpha p) ^ 3 * (u p) ^ 2 + u p - alpha p)) * u p = 0 := by
        linear_combination h1_u
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hu)
    have h2_v : (2 * p.y - v p) * v p = (beta p * v p) ^ 3 - beta p * v p := by
      have hs : p.s = beta p * v p := by dsimp only [beta]; field_simp [hv]
      have hr : p.r = p.y - v p := by dsimp only [v]; ring
      rw [← hs]
      have hlhs : (2 * p.y - v p) * v p = p.y ^ 2 - p.r ^ 2 := by rw [hr]; ring
      rw [hlhs, hm2]
    have h2y_v : 2 * p.y = (beta p) ^ 3 * (v p) ^ 2 + v p - beta p := by
      have : (2 * p.y - ((beta p) ^ 3 * (v p) ^ 2 + v p - beta p)) * v p = 0 := by
        linear_combination h2_v
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hv)
    have hsub_ug : u p - gamma p ≠ 0 := sub_ne_zero.mpr hug
    have hconst : ((alpha p) ^ 3 - (beta p) ^ 3) * (gamma p) ^ 2 = alpha p - beta p := by
      dsimp only [gamma]
      rw [hcube (alpha p) (beta p)]
      field_simp [sub_ne_zero.mpr hab]
    have hAB : A (inverse p) * (u p - gamma p) + B (inverse p) = 0 := by
      have hAB_mul : (A (inverse p) * (u p - gamma p) + B (inverse p)) * (u p - gamma p) = 0 := by
        have hw_mul : (inverse p).w * (u p - gamma p) = v p - gamma p := by
          dsimp only [inverse]; field_simp [hsub_ug]
        have hident : (A (inverse p) * (u p - gamma p) + B (inverse p)) * (u p - gamma p) =
            ((alpha p) ^ 3 * (u p) ^ 2 + u p - alpha p) -
            ((beta p) ^ 3 * (v p) ^ 2 + v p - beta p) := by
          have hA_eq : A (inverse p) * (u p - gamma p) ^ 2 =
              (alpha p) ^ 3 * (u p - gamma p) ^ 2 - (beta p) ^ 3 * (v p - gamma p) ^ 2 := by
            dsimp only [A, inverse]
            field_simp [hsub_ug]
          have hB_eq : B (inverse p) * (u p - gamma p) =
              2 * gamma p * ((alpha p) ^ 3 * (u p - gamma p) - (beta p) ^ 3 * (v p - gamma p)) +
              (u p - v p) := by
            dsimp only [B, c, inverse]
            have : (alpha p - beta p)⁻¹ = gamma p := rfl
            rw [this]
            field_simp [hsub_ug]
            ring
          linear_combination hA_eq + hB_eq - hconst
        rw [hident, ← h2y, ← h2y_v, sub_self]
      exact (mul_eq_zero.mp hAB_mul).resolve_right hsub_ug
    have hh_eq : h (inverse p) = u p - gamma p := by
      dsimp only [h]
      have hB : B (inverse p) = -A (inverse p) * (u p - gamma p) := by
        linear_combination hAB
      rw [hB]
      field_simp [hAinv]
    have hc_eq : c (inverse p) = gamma p := rfl
    have hU_eq : U (inverse p) = u p := by
      dsimp only [U]; rw [hc_eq, hh_eq]; ring
    have hV_eq : V (inverse p) = v p := by
      dsimp only [V]
      rw [hc_eq, hh_eq]
      dsimp only [inverse]
      field_simp [hsub_ug]
      ring
    have hY_eq : Y (inverse p) = p.y := by
      dsimp only [Y]
      rw [hU_eq]
      change ((alpha p) ^ 3 * (u p) ^ 2 + u p - alpha p) / 2 = p.y
      rw [← h2y]
      field_simp [h2_ne]
    refine ⟨⟨hab, hAinv, ?_, ?_, ?_⟩, ?_⟩
    · rw [hh_eq]; exact hsub_ug
    · rw [hU_eq]; exact hu
    · rw [hV_eq]; exact hv
    · have ht' : (inverse p).a * U (inverse p) = p.t := by
        rw [hU_eq]; dsimp only [inverse, alpha]; field_simp [hu]
      have hs' : (inverse p).b * V (inverse p) = p.s := by
        rw [hV_eq]; dsimp only [inverse, beta]; field_simp [hv]
      have hz' : Y (inverse p) - U (inverse p) = p.z := by
        rw [hY_eq, hU_eq]; dsimp only [u]; ring
      have hr' : Y (inverse p) - V (inverse p) = p.r := by
        rw [hY_eq, hV_eq]; dsimp only [v]; ring
      cases p
      dsimp only [forward]
      congr 1
