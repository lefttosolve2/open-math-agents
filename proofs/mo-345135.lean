import OMAStatements.S_mo_345135

open OMA.S_mo_345135

theorem OMA.solution : type_of% @OMA.S_mo_345135.main := by
  have hgen : ∀ k ∈ S, ∃ a b c : ℕ, k = (a + 2 * b, a + 2 * c, a + b + c) := by
    rintro ⟨k1, k2, k3⟩ hk
    change k1 + k2 = 2 * k3 at hk
    by_cases h : k1 ≤ k2
    · refine ⟨k1, 0, (k2 - k1) / 2, ?_⟩
      ext <;> dsimp <;> omega
    · refine ⟨k2, (k1 - k2) / 2, 0, ?_⟩
      ext <;> dsimp <;> omega
  refine ⟨hgen, ?_⟩
  rintro ⟨k1, k2, k3⟩ hk
  have hk_eq : k1 + k2 = 2 * k3 := hk
  have hzero_iff : ∀ x : ℕ × ℕ × ℕ, x ∈ S → (x = 0 ↔ x.2.2 = 0) := by
    rintro ⟨x1, x2, x3⟩ hx
    change x1 + x2 = 2 * x3 at hx
    constructor
    · intro h
      have h' := congrArg (fun p : ℕ × ℕ × ℕ => p.2.2) h
      simpa using h'
    · intro hx3
      dsimp at hx3
      ext <;> simp only [Prod.fst_zero, Prod.snd_zero] <;> omega
  constructor
  · rintro ⟨hk0, hirr⟩
    rcases hgen (k1, k2, k3) hk with ⟨a, b, c, hrep⟩
    have h1 : k1 = a + 2 * b := congrArg Prod.fst hrep
    have h2 : k2 = a + 2 * c := congrArg (fun p => p.2.1) hrep
    have h3 : k3 = a + b + c := congrArg (fun p => p.2.2) hrep
    have hpos : 0 < a + b + c := by
      by_contra h0
      have hk30 : k3 = 0 := by omega
      exact hk0 ((hzero_iff (k1, k2, k3) hk).mpr hk30)
    have hsum1 : a + b + c = 1 := by
      by_contra hne
      have hge2 : 2 ≤ a + b + c := by omega
      by_cases ha : 1 ≤ a
      · let x : ℕ × ℕ × ℕ := (1, 1, 1)
        let y : ℕ × ℕ × ℕ := ((a - 1) + 2 * b, (a - 1) + 2 * c, (a - 1) + b + c)
        have hxS : x ∈ S := by change 1 + 1 = 2 * 1; omega
        have hyS : y ∈ S := by change ((a - 1) + 2 * b) + ((a - 1) + 2 * c) = 2 * ((a - 1) + b + c); omega
        have hxy : x + y = (k1, k2, k3) := by ext <;> dsimp [x, y] <;> omega
        rcases hirr x hxS y hyS hxy with hx0 | hy0
        · have := (hzero_iff x hxS).mp hx0; simp [x] at this
        · have := (hzero_iff y hyS).mp hy0; dsimp [y] at this; omega
      · by_cases hb : 1 ≤ b
        · let x : ℕ × ℕ × ℕ := (2, 0, 1)
          let y : ℕ × ℕ × ℕ := (2 * (b - 1), 2 * c, (b - 1) + c)
          have hxS : x ∈ S := by change 2 + 0 = 2 * 1; omega
          have hyS : y ∈ S := by change 2 * (b - 1) + 2 * c = 2 * ((b - 1) + c); omega
          have hxy : x + y = (k1, k2, k3) := by ext <;> dsimp [x, y] <;> omega
          rcases hirr x hxS y hyS hxy with hx0 | hy0
          · have := (hzero_iff x hxS).mp hx0; simp [x] at this
          · have := (hzero_iff y hyS).mp hy0; dsimp [y] at this; omega
        · let x : ℕ × ℕ × ℕ := (0, 2, 1)
          let y : ℕ × ℕ × ℕ := (0, 2 * (c - 1), c - 1)
          have hxS : x ∈ S := by change 0 + 2 = 2 * 1; omega
          have hyS : y ∈ S := by change 0 + 2 * (c - 1) = 2 * (c - 1); omega
          have hxy : x + y = (k1, k2, k3) := by ext <;> dsimp [x, y] <;> omega
          rcases hirr x hxS y hyS hxy with hx0 | hy0
          · have := (hzero_iff x hxS).mp hx0; simp [x] at this
          · have := (hzero_iff y hyS).mp hy0; dsimp [y] at this; omega
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    by_cases ha : a = 1
    · left; ext <;> dsimp <;> omega
    · by_cases hb : b = 1
      · right; left; ext <;> dsimp <;> omega
      · right; right; ext <;> dsimp <;> omega
  · intro hmem
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    have hk3_eq : k3 = 1 := by
      rcases hmem with h | h | h <;>
        exact congrArg (fun p : ℕ × ℕ × ℕ => p.2.2) h
    refine ⟨?_, ?_⟩
    · intro h0
      have h' := (hzero_iff (k1, k2, k3) hk).mp h0
      dsimp at h'
      omega
    · rintro ⟨x1, x2, x3⟩ hx ⟨y1, y2, y3⟩ hy hxy
      have hz : x3 + y3 = 1 := by
        have := congrArg (fun p : ℕ × ℕ × ℕ => p.2.2) hxy
        dsimp at this
        omega
      by_cases hx3 : x3 = 0
      · left; exact (hzero_iff (x1, x2, x3) hx).mpr hx3
      · right; exact (hzero_iff (y1, y2, y3) hy).mpr (by dsimp; omega)
