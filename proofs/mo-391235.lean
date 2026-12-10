import OMAStatements.S_mo_391235

open OMA.S_mo_391235

theorem OMA.solution : type_of% @OMA.S_mo_391235.main := by
  intro G W R K _ _ _ _ N p n hp x hx χ ht s hs hn u v b
  intro d
  have hd : (n (u*v) : G) * ((d : N) : G) = (n u : G) * (n v : G) := by
    simp [d]
  have h1 : ((n u : G) * (n v : G)) * x b 1 * ((n u : G) * (n v : G))⁻¹
      = x (u • v • b) (s u (v • b) * (s v b * 1)) := by
    rw [← hn u (v • b), ← hn v b]
    group
  have h3 : ((n (u*v) : G) * ((d : N) : G)) * x b 1 * ((n (u*v) : G) * ((d : N) : G))⁻¹
      = x ((u*v) • b) (s (u*v) b * ((χ b d : K) * 1)) := by
    rw [← hn (u*v) b, ← ht d b]
    group
  have e : x ((u*v) • b) (s (u*v) b * ((χ b d : K) * 1))
      = x ((u*v) • b) (s u (v • b) * (s v b * 1)) := by
    rw [← h3, hd, h1, mul_smul]
  have key : s (u*v) b * (χ b d : K) = s u (v • b) * s v b := by
    have k := hx _ e
    simp only [mul_one] at k
    exact k
  have hsq : s (u*v) b * s (u*v) b = 1 := by
    rcases hs (u*v) b with h | h <;> rw [h] <;> simp
  have hχ : (χ b d : K) = s (u*v) b * (s u (v • b) * s v b) := by
    rw [← key, ← mul_assoc, hsq, one_mul]
  refine ⟨key, ?_⟩
  rw [hχ]
  rcases hs (u*v) b with ha | ha <;> rcases hs u (v • b) with hb | hb <;>
    rcases hs v b with hc | hc <;> rw [ha, hb, hc] <;> simp
