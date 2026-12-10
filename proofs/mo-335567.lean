import OMAStatements.S_mo_335567

open OMA.S_mo_335567

theorem OMA.solution : type_of% @OMA.S_mo_335567.main := by
  intro G _ N₁ M₁ N M K hM nested iwasawa X₁ X _ _ restrict χ₁ χ restriction unipotent H₁ H
    height₁ height x
  obtain ⟨n, hn, m, hm, k, hk, rfl⟩ := iwasawa x
  obtain ⟨a, ha, u, huN, huM, rfl⟩ := nested n hn
  ext c
  have hum : u * m ∈ M := M.mul_mem huM (hM hm)
  have e1 : a * u * m * k = a * (u * m) * k := by group
  rw [AddMonoidHom.comp_apply, height₁ (a * u) hn m hm k hk, restriction, e1,
    height a ha (u * m) hum k hk]
  have e2 : (⟨u * m, hum⟩ : M) = ⟨u, huM⟩ * ⟨m, hM hm⟩ := rfl
  rw [e2, map_mul, unipotent c u huM huN, one_mul]
