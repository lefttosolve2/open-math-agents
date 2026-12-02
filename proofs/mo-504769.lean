import OMAStatements.S_mo_504769

theorem OMA.solution : type_of% @OMA.S_mo_504769.main := by
  intro G _ A B
  constructor
  · intro h
    rw [eq_bot_iff]
    intro x hx
    have hxA : x ∈ A := hx.1
    have hxB : x ∈ B := hx.2
    have key : ((⟨x, hxA⟩ : A), (1 : B)) = ((1 : A), (⟨x, hxB⟩ : B)) := by
      apply h
      simp
    have h1 : (⟨x, hxA⟩ : A) = 1 := congrArg Prod.fst key
    have h2 : x = 1 := congrArg Subtype.val h1
    rw [Subgroup.mem_bot]
    exact h2
  · intro h
    rintro ⟨a, b⟩ ⟨a', b'⟩ hab
    have hab' : (a : G) * (b : G) = (a' : G) * (b' : G) := hab
    have hmem : (a' : G)⁻¹ * (a : G) ∈ A ⊓ B := by
      refine ⟨A.mul_mem (A.inv_mem a'.2) a.2, ?_⟩
      have e : (a' : G)⁻¹ * (a : G) = (b' : G) * (b : G)⁻¹ := by
        calc (a' : G)⁻¹ * (a : G) = (a' : G)⁻¹ * ((a : G) * (b : G)) * (b : G)⁻¹ := by group
          _ = (a' : G)⁻¹ * ((a' : G) * (b' : G)) * (b : G)⁻¹ := by rw [hab']
          _ = (b' : G) * (b : G)⁻¹ := by group
      have hb : (b' : G) * (b : G)⁻¹ ∈ B := B.mul_mem b'.2 (B.inv_mem b.2)
      have hb2 : (a' : G)⁻¹ * (a : G) ∈ B := by
        rw [e]
        exact hb
      exact hb2
    rw [h, Subgroup.mem_bot] at hmem
    have ha : (a : G) = (a' : G) := by
      calc (a : G) = (a' : G) * ((a' : G)⁻¹ * (a : G)) := by group
        _ = (a' : G) := by rw [hmem, mul_one]
    have hb : (b : G) = (b' : G) := by
      rw [ha] at hab'
      exact mul_left_cancel hab'
    exact Prod.ext (Subtype.ext ha) (Subtype.ext hb)
