import OMAStatements.S_mo_430441

open scoped BigOperators

namespace OMA.S_mo_430441_proof

private lemma mem_closure_split {S : Set ℝ} {s : ℝ}
    (hS : AddSubsemigroup.closure S = ⊤) (x : ℝ) :
    x ∈ AddSubsemigroup.closure (S \ {s}) ∨
      (∃ n : ℕ, 0 < n ∧ x = (n : ℝ) * s) ∨
      (∃ h ∈ AddSubsemigroup.closure (S \ {s}), ∃ n : ℕ, 0 < n ∧ x = h + (n : ℝ) * s) := by
  let H := AddSubsemigroup.closure (S \ {s})
  let K : AddSubsemigroup ℝ :=
    { carrier := {y | y ∈ H ∨ (∃ n : ℕ, 0 < n ∧ y = (n : ℝ) * s) ∨
        (∃ h ∈ H, ∃ n : ℕ, 0 < n ∧ y = h + (n : ℝ) * s)}
      add_mem' := by
        intro a b ha hb
        rcases ha with ha | ⟨n, hn, rfl⟩ | ⟨h₁, hh₁, n, hn, rfl⟩
        · rcases hb with hb | ⟨m, hm, rfl⟩ | ⟨h₂, hh₂, m, hm, rfl⟩
          · exact Or.inl (H.add_mem ha hb)
          · exact Or.inr (Or.inr ⟨a, ha, m, hm, rfl⟩)
          · exact Or.inr (Or.inr ⟨a + h₂, H.add_mem ha hh₂, m, hm, by ring⟩)
        · rcases hb with hb | ⟨m, hm, rfl⟩ | ⟨h₂, hh₂, m, hm, rfl⟩
          · exact Or.inr (Or.inr ⟨b, hb, n, hn, by ring⟩)
          · exact Or.inr (Or.inl ⟨n + m, by omega, by push_cast; ring⟩)
          · exact Or.inr (Or.inr ⟨h₂, hh₂, n + m, by omega, by push_cast; ring⟩)
        · rcases hb with hb | ⟨m, hm, rfl⟩ | ⟨h₂, hh₂, m, hm, rfl⟩
          · exact Or.inr (Or.inr ⟨h₁ + b, H.add_mem hh₁ hb, n, hn, by ring⟩)
          · exact Or.inr (Or.inr ⟨h₁, hh₁, n + m, by omega, by push_cast; ring⟩)
          · exact Or.inr (Or.inr ⟨h₁ + h₂, H.add_mem hh₁ hh₂, n + m, by omega, by push_cast; ring⟩) }
  have hSK : S ⊆ K := by
    intro y hy
    by_cases hys : y = s
    · subst hys
      exact Or.inr (Or.inl ⟨1, Nat.one_pos, by simp⟩)
    · exact Or.inl (AddSubsemigroup.subset_closure ⟨hy, hys⟩)
  have htop : (⊤ : AddSubsemigroup ℝ) ≤ K := by
    rw [← hS]
    exact AddSubsemigroup.closure_le.mpr hSK
  exact htop (AddSubsemigroup.mem_top x)

private lemma zero_not_mem_of_minimal {S : Set ℝ}
    (hS : AddSubsemigroup.closure S = ⊤)
    (hmin : ∀ T : Set ℝ, T ⊂ S → AddSubsemigroup.closure T ≠ ⊤) :
    (0 : ℝ) ∉ S := by
  intro h0
  have hne : ∀ x : ℝ, x ≠ 0 → x ∈ AddSubsemigroup.closure (S \ {0}) := by
    intro x
    have hx : x ∈ AddSubsemigroup.closure S := by rw [hS]; trivial
    induction hx using AddSubsemigroup.closure_induction with
    | mem y hy =>
      intro hy0
      exact AddSubsemigroup.subset_closure ⟨hy, hy0⟩
    | add y z _ _ ihy ihz =>
      intro hyz
      by_cases hy0 : y = 0
      · subst hy0; rw [zero_add] at hyz ⊢; exact ihz hyz
      · by_cases hz0 : z = 0
        · subst hz0; rw [add_zero] at hyz ⊢; exact ihy hyz
        · exact AddSubsemigroup.add_mem _ (ihy hy0) (ihz hz0)
  have h1 : (1 : ℝ) ∈ AddSubsemigroup.closure (S \ {0}) := hne 1 one_ne_zero
  have hm1 : (-1 : ℝ) ∈ AddSubsemigroup.closure (S \ {0}) := hne (-1) (by norm_num)
  have h0mem : (0 : ℝ) ∈ AddSubsemigroup.closure (S \ {0}) := by
    have := AddSubsemigroup.add_mem _ h1 hm1
    simpa using this
  have hsub : S ⊆ AddSubsemigroup.closure (S \ {0}) := by
    intro y hy
    by_cases hy0 : y = 0
    · subst hy0; exact h0mem
    · exact AddSubsemigroup.subset_closure ⟨hy, hy0⟩
  have heq : AddSubsemigroup.closure (S \ {0}) = ⊤ := by
    apply le_antisymm le_top
    rw [← hS]
    exact AddSubsemigroup.closure_le.mpr hsub
  exact hmin (S \ {0}) (Set.sdiff_singleton_ssubset.mpr h0) heq

private lemma self_not_mem_closure_diff {S : Set ℝ}
    (hS : AddSubsemigroup.closure S = ⊤)
    (hmin : ∀ T : Set ℝ, T ⊂ S → AddSubsemigroup.closure T ≠ ⊤)
    {s : ℝ} (hs : s ∈ S) :
    s ∉ AddSubsemigroup.closure (S \ {s}) := by
  intro hmem
  have hsub : S ⊆ AddSubsemigroup.closure (S \ {s}) := by
    intro y hy
    by_cases hys : y = s
    · subst hys; exact hmem
    · exact AddSubsemigroup.subset_closure ⟨hy, hys⟩
  have heq : AddSubsemigroup.closure (S \ {s}) = ⊤ := by
    apply le_antisymm le_top
    rw [← hS]
    exact AddSubsemigroup.closure_le.mpr hsub
  exact hmin (S \ {s}) (Set.sdiff_singleton_ssubset.mpr hs) heq

private lemma exists_neg_rat_mul_mem {S : Set ℝ}
    (hS : AddSubsemigroup.closure S = ⊤)
    (hmin : ∀ T : Set ℝ, T ⊂ S → AddSubsemigroup.closure T ≠ ⊤)
    {s : ℝ} (hs : s ∈ S) :
    ∃ u : ℚ, u < 0 ∧ (u : ℝ) * s ∈ AddSubsemigroup.closure (S \ {s}) := by
  have hs0 : s ≠ 0 := fun h => zero_not_mem_of_minimal hS hmin (h ▸ hs)
  have hs_not : s ∉ AddSubsemigroup.closure (S \ {s}) := self_not_mem_closure_diff hS hmin hs
  rcases mem_closure_split hS (s := s) ((1 / 2 : ℝ) * s) with h1 | ⟨n, hn, h2⟩ | ⟨h, hh, n, hn, h3⟩
  · exfalso
    apply hs_not
    have := AddSubsemigroup.add_mem _ h1 h1
    have hEq : (1 / 2 : ℝ) * s + (1 / 2 : ℝ) * s = s := by ring
    rwa [hEq] at this
  · exfalso
    have hEq : (1 / 2 : ℝ) = (n : ℝ) := mul_right_cancel₀ hs0 h2
    have hge : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  · refine ⟨(1 / 2 : ℚ) - (n : ℚ), ?_, ?_⟩
    · have hge : (1 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
      linarith
    · have hEq : (((1 / 2 : ℚ) - (n : ℚ) : ℚ) : ℝ) * s = h := by
        push_cast
        linarith
      rwa [hEq]

private lemma pos_nat_mul_mem {A : AddSubsemigroup ℚ} {x : ℚ} (hx : x ∈ A)
    {n : ℕ} (hn : 0 < n) : (n : ℚ) * x ∈ A := by
  induction n, hn using Nat.le_induction with
  | base => simpa using hx
  | succ k hk ih =>
    push_cast
    rw [add_mul, one_mul]
    exact A.add_mem ih hx

private lemma neg_mem_of_pos_neg {A : AddSubsemigroup ℚ} {a b : ℚ}
    (ha : a ∈ A) (hb : b ∈ A) (ha_pos : 0 < a) (hb_neg : b < 0) :
    -a ∈ A ∧ -b ∈ A ∧ (0 : ℚ) ∈ A := by
  have hb'_pos : 0 < -b := neg_pos.mpr hb_neg
  have ha_num : 0 < a.num := Rat.num_pos.mpr ha_pos
  have hb_num : 0 < (-b).num := Rat.num_pos.mpr hb'_pos
  set p : ℕ := a.den * (-b).num.toNat
  set k : ℕ := a.num.toNat * (-b).den
  have hp : 0 < p := Nat.mul_pos a.den_pos (Int.pos_iff_toNat_pos.mp hb_num)
  have hk : 0 < k := Nat.mul_pos (Int.pos_iff_toNat_pos.mp ha_num) (-b).den_pos
  have hcancel : (p : ℚ) * a + (k : ℚ) * b = 0 := by
    have ha_eq : (a.den : ℚ) * a = (a.num : ℚ) := by
      rw [← Rat.mul_den_eq_num, mul_comm]
    have hb_eq : ((-b).den : ℚ) * (-b) = ((-b).num : ℚ) := by
      rw [← Rat.mul_den_eq_num, mul_comm]
    have ha_toNat : ((a.num.toNat : ℕ) : ℚ) = (a.num : ℚ) := by
      have : (a.num.toNat : ℤ) = a.num := Int.toNat_of_nonneg (le_of_lt ha_num)
      exact_mod_cast this
    have hb_toNat : (((-b).num.toNat : ℕ) : ℚ) = ((-b).num : ℚ) := by
      have : ((-b).num.toNat : ℤ) = (-b).num := Int.toNat_of_nonneg (le_of_lt hb_num)
      exact_mod_cast this
    simp only [p, k]
    push_cast
    rw [ha_toNat, hb_toNat]
    have h1 : (a.den : ℚ) * ((-b).num : ℚ) * a = ((-b).num : ℚ) * (a.num : ℚ) := by
      calc (a.den : ℚ) * ((-b).num : ℚ) * a
          = ((-b).num : ℚ) * ((a.den : ℚ) * a) := by ring
        _ = ((-b).num : ℚ) * (a.num : ℚ) := by rw [ha_eq]
    have h2 : (a.num : ℚ) * ((-b).den : ℚ) * b = -(a.num : ℚ) * ((-b).num : ℚ) := by
      calc (a.num : ℚ) * ((-b).den : ℚ) * b
          = -(a.num : ℚ) * (((-b).den : ℚ) * (-b)) := by ring
        _ = -(a.num : ℚ) * ((-b).num : ℚ) := by rw [hb_eq]
    linarith
  have h0 : (0 : ℚ) ∈ A := by
    rw [← hcancel]
    exact A.add_mem (pos_nat_mul_mem ha hp) (pos_nat_mul_mem hb hk)
  have hna : -a ∈ A := by
    have h1 : 0 < 2 * p - 1 := by omega
    have h2 : 0 < 2 * k := by omega
    have heq : ((2 * p - 1 : ℕ) : ℚ) * a + ((2 * k : ℕ) : ℚ) * b = -a := by
      have hcast : ((2 * p - 1 : ℕ) : ℚ) = 2 * (p : ℚ) - 1 := by
        have : 1 ≤ 2 * p := by omega
        rw [Nat.cast_sub this]; push_cast; ring
      rw [hcast]
      push_cast
      linarith
    rw [← heq]
    exact A.add_mem (pos_nat_mul_mem ha h1) (pos_nat_mul_mem hb h2)
  have hnb : -b ∈ A := by
    have h1 : 0 < 2 * p := by omega
    have h2 : 0 < 2 * k - 1 := by omega
    have heq : ((2 * p : ℕ) : ℚ) * a + ((2 * k - 1 : ℕ) : ℚ) * b = -b := by
      have hcast : ((2 * k - 1 : ℕ) : ℚ) = 2 * (k : ℚ) - 1 := by
        have : 1 ≤ 2 * k := by omega
        rw [Nat.cast_sub this]; push_cast; ring
      rw [hcast]
      push_cast
      linarith
    rw [← heq]
    exact A.add_mem (pos_nat_mul_mem ha h1) (pos_nat_mul_mem hb h2)
  exact ⟨hna, hnb, h0⟩

private lemma no_pos_rat_mul_mem {S : Set ℝ}
    (hS : AddSubsemigroup.closure S = ⊤)
    (hmin : ∀ T : Set ℝ, T ⊂ S → AddSubsemigroup.closure T ≠ ⊤)
    {s : ℝ} (hs : s ∈ S) :
    ∀ q : ℚ, 0 < q → (q : ℝ) * s ∉ AddSubsemigroup.closure (S \ {s}) := by
  intro q hq_pos hq_mem
  have hs0 : s ≠ 0 := fun h => zero_not_mem_of_minimal hS hmin (h ▸ hs)
  have hs_not : s ∉ AddSubsemigroup.closure (S \ {s}) := self_not_mem_closure_diff hS hmin hs
  obtain ⟨u₀, hu₀_neg, hu₀_mem⟩ := exists_neg_rat_mul_mem hS hmin hs
  let H := AddSubsemigroup.closure (S \ {s})
  let A : AddSubsemigroup ℚ :=
    { carrier := {u : ℚ | (u : ℝ) * s ∈ H}
      add_mem' := by
        intro x y hx hy
        change ((x + y : ℚ) : ℝ) * s ∈ H
        push_cast
        rw [add_mul]
        exact H.add_mem hx hy }
  have h1_not : (1 : ℚ) ∉ A := by
    intro h1
    apply hs_not
    change ((1 : ℚ) : ℝ) * s ∈ H at h1
    simpa using h1
  have hqA : q ∈ A := hq_mem
  have hu₀A : u₀ ∈ A := hu₀_mem
  have h0A : (0 : ℚ) ∈ A := (neg_mem_of_pos_neg hqA hu₀A hq_pos hu₀_neg).2.2
  let G : AddSubgroup ℚ :=
    { carrier := A
      add_mem' := A.add_mem'
      zero_mem' := h0A
      neg_mem' := by
        intro x hx
        rcases lt_trichotomy x 0 with hx_neg | rfl | hx_pos
        · exact (neg_mem_of_pos_neg hqA hx hq_pos hx_neg).2.1
        · simpa using h0A
        · exact (neg_mem_of_pos_neg hx hu₀A hx_pos hu₀_neg).1 }
  have hcover : ∀ r : ℚ, ∃ z : ℤ, r - (z : ℚ) ∈ G := by
    intro r
    rcases mem_closure_split hS (s := s) ((r : ℝ) * s) with h1 | ⟨n, _, h2⟩ | ⟨h, hh, n, _, h3⟩
    · refine ⟨0, ?_⟩
      change (((r - (0 : ℤ) : ℚ) : ℝ) * s) ∈ H
      simpa using h1
    · have heq : (r : ℝ) = (n : ℝ) := mul_right_cancel₀ hs0 h2
      have hr : r = (n : ℚ) := by exact_mod_cast heq
      exact ⟨(n : ℤ), by simp [hr]⟩
    · refine ⟨(n : ℤ), ?_⟩
      change (((r - (n : ℤ) : ℚ) : ℝ) * s) ∈ H
      have heq : (((r - (n : ℤ) : ℚ) : ℝ) * s) = h := by
        push_cast
        linarith
      rwa [heq]
  obtain ⟨n, hn⟩ := hcover (1 / 2)
  have hM : ((1 - 2 * n : ℤ) : ℚ) ∈ G := by
    have := G.add_mem hn hn
    have heq : (1 / 2 - (n : ℚ)) + (1 / 2 - (n : ℚ)) = ((1 - 2 * n : ℤ) : ℚ) := by
      push_cast; ring
    rwa [heq] at this
  set M : ℤ := 1 - 2 * n
  have hM0 : M ≠ 0 := by omega
  have hM0q : (M : ℚ) ≠ 0 := by exact_mod_cast hM0
  obtain ⟨k, hk⟩ := hcover (1 / (M : ℚ))
  have h1Mk : (1 - (M * k : ℤ) : ℚ) ∈ G := by
    have := G.zsmul_mem hk M
    rw [zsmul_eq_mul] at this
    have heq : (M : ℚ) * (1 / (M : ℚ) - (k : ℚ)) = (1 - (M * k : ℤ) : ℚ) := by
      push_cast
      field_simp [hM0q]
    rwa [heq] at this
  have hMk : ((M * k : ℤ) : ℚ) ∈ G := by
    have := G.zsmul_mem hM k
    rw [zsmul_eq_mul] at this
    have heq : (k : ℚ) * (M : ℚ) = ((M * k : ℤ) : ℚ) := by push_cast; ring
    rwa [heq] at this
  have h1G : (1 : ℚ) ∈ G := by
    have := G.add_mem h1Mk hMk
    have heq : (1 - (M * k : ℤ) : ℚ) + ((M * k : ℤ) : ℚ) = 1 := by ring
    rwa [heq] at this
  exact h1_not h1G

private structure SublinearExt (f : ℝ → ℝ) where
  W : Submodule ℚ ℝ
  φ : W →ₗ[ℚ] ℝ
  hle : ∀ w : W, φ w ≤ f w

private instance (f : ℝ → ℝ) : PartialOrder (SublinearExt f) where
  le a b := ∃ h : a.W ≤ b.W, ∀ w : a.W, b.φ ⟨w.1, h w.2⟩ = a.φ w
  le_refl a := ⟨le_rfl, fun _ => rfl⟩
  le_trans a b c hab hbc := by
    rcases hab with ⟨h1, e1⟩
    rcases hbc with ⟨h2, e2⟩
    exact ⟨le_trans h1 h2, fun w => by rw [e2 ⟨w.1, h1 w.2⟩, e1 w]⟩
  le_antisymm a b hab hba := by
    rcases hab with ⟨h1, e1⟩
    rcases hba with ⟨h2, _⟩
    have hW : a.W = b.W := le_antisymm h1 h2
    cases a with
    | mk Wa φa hlea =>
      cases b with
      | mk Wb φb hleb =>
        dsimp at hW h1 e1
        subst hW
        congr
        ext w
        exact (e1 w).symm

private lemma exists_qlinear_le_sublinear {f : ℝ → ℝ}
    (hadd : ∀ x y, f (x + y) ≤ f x + f y)
    (hsmul : ∀ q : ℚ, 0 < q → ∀ x, f ((q : ℝ) * x) = (q : ℝ) * f x)
    (W₀ : Submodule ℚ ℝ) (φ₀ : W₀ →ₗ[ℚ] ℝ) (hφ₀ : ∀ w : W₀, φ₀ w ≤ f w) :
    ∃ φ : ℝ →ₗ[ℚ] ℝ, (∀ x, φ x ≤ f x) ∧ (∀ w : W₀, φ w = φ₀ w) := by
  let p₀ : SublinearExt f := ⟨W₀, φ₀, hφ₀⟩
  have hchain : ∀ c : Set (SublinearExt f), IsChain (· ≤ ·) c →
      ∃ ub : SublinearExt f, ∀ a ∈ c, a ≤ ub := by
    intro c hc
    by_cases hne : c.Nonempty
    · let W : Submodule ℚ ℝ := ⨆ a : c, a.1.W
      have hmem_iff : ∀ x, x ∈ W ↔ ∃ a ∈ c, x ∈ a.W := by
        intro x
        constructor
        · intro hx
          have hdir : Directed (· ≤ ·) (fun a : c => a.1.W) := by
            intro ⟨a, ha⟩ ⟨b, hb⟩
            rcases hc.total ha hb with hab | hba
            · exact ⟨⟨b, hb⟩, hab.1, le_rfl⟩
            · exact ⟨⟨a, ha⟩, le_rfl, hba.1⟩
          have : Nonempty c := hne.to_subtype
          rw [Submodule.mem_iSup_of_directed _ hdir] at hx
          rcases hx with ⟨⟨a, ha⟩, hxa⟩
          exact ⟨a, ha, hxa⟩
        · rintro ⟨a, ha, hxa⟩
          exact Submodule.mem_iSup_of_mem ⟨a, ha⟩ hxa
      have hcompat : ∀ a ∈ c, ∀ b ∈ c, ∀ x (hxa : x ∈ a.W) (hxb : x ∈ b.W),
          a.φ ⟨x, hxa⟩ = b.φ ⟨x, hxb⟩ := by
        intro a ha b hb x hxa hxb
        rcases hc.total ha hb with ⟨h, e⟩ | ⟨h, e⟩
        · exact (e ⟨x, hxa⟩).symm
        · exact e ⟨x, hxb⟩
      let φfun : W → ℝ := fun w =>
        let h := (hmem_iff w.1).mp w.2
        (Classical.choose h).φ ⟨w.1, (Classical.choose_spec h).2⟩
      have hφfun_eq : ∀ (a : SublinearExt f) (ha : a ∈ c) (x : ℝ) (hxa : x ∈ a.W),
          φfun ⟨x, (hmem_iff x).mpr ⟨a, ha, hxa⟩⟩ = a.φ ⟨x, hxa⟩ := by
        intro a ha x hxa
        dsimp [φfun]
        have h := (hmem_iff x).mp ((hmem_iff x).mpr ⟨a, ha, hxa⟩)
        exact hcompat (Classical.choose h) (Classical.choose_spec h).1 a ha x
          (Classical.choose_spec h).2 hxa
      let φ : W →ₗ[ℚ] ℝ :=
        { toFun := φfun
          map_add' := by
            intro x y
            obtain ⟨a, ha, hxa⟩ := (hmem_iff x.1).mp x.2
            obtain ⟨b, hb, hyb⟩ := (hmem_iff y.1).mp y.2
            rcases hc.total ha hb with ⟨hab, _⟩ | ⟨hba, _⟩
            · have hxb : x.1 ∈ b.W := hab hxa
              have hxyb : x.1 + y.1 ∈ b.W := b.W.add_mem hxb hyb
              have h1 := hφfun_eq b hb (x.1 + y.1) hxyb
              have h2 := hφfun_eq b hb x.1 hxb
              have h3 := hφfun_eq b hb y.1 hyb
              change φfun ⟨x.1 + y.1, _⟩ = φfun ⟨x.1, _⟩ + φfun ⟨y.1, _⟩
              rw [h1, h2, h3, ← map_add]
              rfl
            · have hya : y.1 ∈ a.W := hba hyb
              have hxya : x.1 + y.1 ∈ a.W := a.W.add_mem hxa hya
              have h1 := hφfun_eq a ha (x.1 + y.1) hxya
              have h2 := hφfun_eq a ha x.1 hxa
              have h3 := hφfun_eq a ha y.1 hya
              change φfun ⟨x.1 + y.1, _⟩ = φfun ⟨x.1, _⟩ + φfun ⟨y.1, _⟩
              rw [h1, h2, h3, ← map_add]
              rfl
          map_smul' := by
            intro q x
            obtain ⟨a, ha, hxa⟩ := (hmem_iff x.1).mp x.2
            have hqxa : q • x.1 ∈ a.W := a.W.smul_mem q hxa
            have h1 := hφfun_eq a ha (q • x.1) hqxa
            have h2 := hφfun_eq a ha x.1 hxa
            change φfun ⟨q • x.1, _⟩ = q • φfun ⟨x.1, _⟩
            rw [h1, h2, ← map_smul]
            rfl }
      have hle : ∀ w : W, φ w ≤ f w := by
        intro w
        obtain ⟨a, ha, hwa⟩ := (hmem_iff w.1).mp w.2
        have h1 := hφfun_eq a ha w.1 hwa
        change φfun ⟨w.1, _⟩ ≤ f w.1
        rw [h1]
        exact a.hle ⟨w.1, hwa⟩
      refine ⟨⟨W, φ, hle⟩, fun a ha => ⟨?_, ?_⟩⟩
      · exact fun x hxa => (hmem_iff x).mpr ⟨a, ha, hxa⟩
      · intro w
        exact hφfun_eq a ha w.1 w.2
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      subst hne
      exact ⟨p₀, fun _ h => h.elim⟩
  obtain ⟨m, hm_ge, hm_max⟩ := zorn_le_nonempty_Ici₀ p₀
    (fun c _ hc _ _ => hchain c hc) p₀ le_rfl
  have hm_top : m.W = ⊤ := by
    by_contra hne
    have hnot : ∃ x : ℝ, x ∉ m.W := by
      by_contra hall
      push Not at hall
      apply hne
      ext x
      simp [hall x]
    obtain ⟨x, hx⟩ := hnot
    let L : Set ℝ := {r | ∃ w : m.W, r = m.φ w - f (w.1 - x)}
    have hL_ne : L.Nonempty := ⟨m.φ 0 - f (0 - x), 0, rfl⟩
    have hL_bdd : BddAbove L := by
      refine ⟨f (0 + x) - m.φ 0, ?_⟩
      rintro r ⟨w, rfl⟩
      have h1 : m.φ w ≤ f w.1 := m.hle w
      have h2 : f w.1 ≤ f (w.1 - x) + f (0 + x) := by
        have := hadd (w.1 - x) (0 + x)
        simpa [sub_add_add_cancel] using this
      simp only [map_zero, sub_zero]
      linarith
    set c : ℝ := sSup L
    have hc_lower : ∀ w : m.W, m.φ w - f (w.1 - x) ≤ c := by
      intro w
      exact le_csSup hL_bdd ⟨w, rfl⟩
    have hc_upper : ∀ w : m.W, c ≤ f (w.1 + x) - m.φ w := by
      intro w
      apply csSup_le hL_ne
      rintro r ⟨w', rfl⟩
      have h1 : m.φ (w' + w) ≤ f (w'.1 + w.1) := m.hle (w' + w)
      have h2 : f (w'.1 + w.1) ≤ f (w'.1 - x) + f (w.1 + x) := by
        have := hadd (w'.1 - x) (w.1 + x)
        have heq : (w'.1 - x) + (w.1 + x) = w'.1 + w.1 := by ring
        rwa [heq] at this
      rw [map_add] at h1
      linarith
    let W' : Submodule ℚ ℝ := m.W ⊔ Submodule.span ℚ {x}
    have huniq : ∀ (w₁ w₂ : m.W) (q₁ q₂ : ℚ),
        w₁.1 + (q₁ : ℝ) * x = w₂.1 + (q₂ : ℝ) * x → w₁ = w₂ ∧ q₁ = q₂ := by
      intro w₁ w₂ q₁ q₂ heq
      have hq : q₁ = q₂ := by
        by_contra hne_q
        have hne_sub : (q₁ - q₂ : ℚ) ≠ 0 := sub_ne_zero.mpr hne_q
        have hmem_x : x ∈ m.W := by
          have h1 : (q₁ - q₂) • x = w₂.1 - w₁.1 := by
            rw [Rat.smul_def]
            push_cast
            linarith
          have h2 : (q₁ - q₂) • x ∈ m.W := by
            rw [h1]
            exact m.W.sub_mem w₂.2 w₁.2
          have h3 : (q₁ - q₂)⁻¹ • ((q₁ - q₂) • x) ∈ m.W := m.W.smul_mem _ h2
          rwa [inv_smul_smul₀ hne_sub] at h3
        exact hx hmem_x
      subst hq
      have hw : w₁.1 = w₂.1 := by linarith
      exact ⟨Subtype.ext hw, rfl⟩
    have hrep : ∀ y ∈ W', ∃ w : m.W, ∃ q : ℚ, y = w.1 + (q : ℝ) * x := by
      intro y hy
      rw [Submodule.mem_sup] at hy
      rcases hy with ⟨w, hw, z, hz, rfl⟩
      rw [Submodule.mem_span_singleton] at hz
      rcases hz with ⟨q, rfl⟩
      exact ⟨⟨w, hw⟩, q, by rw [Rat.smul_def]⟩
    let φ'fun : W' → ℝ := fun y =>
      let h := hrep y.1 y.2
      let q : ℚ := Classical.choose (Classical.choose_spec h)
      m.φ (Classical.choose h) + (q : ℝ) * c
    have hφ'eq : ∀ (w : m.W) (q : ℚ) (hy : w.1 + (q : ℝ) * x ∈ W'),
        φ'fun ⟨w.1 + (q : ℝ) * x, hy⟩ = m.φ w + (q : ℝ) * c := by
      intro w q hy
      dsimp [φ'fun]
      set h := hrep (w.1 + (q : ℝ) * x) hy
      have heq := Classical.choose_spec (Classical.choose_spec h)
      obtain ⟨hw, hq⟩ := huniq w (Classical.choose h) q (Classical.choose (Classical.choose_spec h)) heq
      congr 1
      · exact congrArg m.φ hw.symm
      · exact congrArg (fun t : ℚ => (t : ℝ) * c) hq.symm
    have hφ'val : ∀ (y : W') (w : m.W) (q : ℚ),
        y.1 = w.1 + (q : ℝ) * x → φ'fun y = m.φ w + (q : ℝ) * c := by
      intro y w q h
      have hy : y = ⟨w.1 + (q : ℝ) * x, h ▸ y.2⟩ := Subtype.ext h
      rw [hy, hφ'eq]
    let φ' : W' →ₗ[ℚ] ℝ :=
      { toFun := φ'fun
        map_add' := by
          intro y₁ y₂
          obtain ⟨w₁, q₁, h₁⟩ := hrep y₁.1 y₁.2
          obtain ⟨w₂, q₂, h₂⟩ := hrep y₂.1 y₂.2
          have h12 : (y₁ + y₂).1 = (w₁ + w₂).1 + ((q₁ + q₂ : ℚ) : ℝ) * x := by
            change y₁.1 + y₂.1 = (w₁.1 + w₂.1) + ((q₁ + q₂ : ℚ) : ℝ) * x
            push_cast; simp [h₁, h₂]; ring
          rw [hφ'val (y₁ + y₂) (w₁ + w₂) (q₁ + q₂) h12,
              hφ'val y₁ w₁ q₁ h₁, hφ'val y₂ w₂ q₂ h₂, map_add]
          push_cast; ring
        map_smul' := by
          intro r y
          obtain ⟨w, q, h⟩ := hrep y.1 y.2
          have hry : (r • y).1 = (r • w).1 + ((r * q : ℚ) : ℝ) * x := by
            change r • y.1 = r • w.1 + ((r * q : ℚ) : ℝ) * x
            rw [h, Rat.smul_def, Rat.smul_def]
            push_cast; ring
          rw [hφ'val (r • y) (r • w) (r * q) hry, hφ'val y w q h, map_smul,
              Rat.smul_def, Rat.smul_def]
          dsimp
          push_cast; ring }
    have hle' : ∀ y : W', φ' y ≤ f y.1 := by
      intro y
      obtain ⟨w, q, h⟩ := hrep y.1 y.2
      change φ'fun y ≤ f y.1
      rw [hφ'val y w q h, h]
      rcases lt_trichotomy q 0 with hq_neg | rfl | hq_pos
      · set r : ℚ := -q
        have hr_pos : 0 < r := neg_pos.mpr hq_neg
        have hr_pos_r : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr_pos
        have hlow := hc_lower (r⁻¹ • w)
        rw [map_smul, Rat.smul_def] at hlow
        have hscale : (r : ℝ) * (f ((r⁻¹ • w).1 - x)) = f (w.1 + (q : ℝ) * x) := by
          rw [← hsmul r hr_pos]
          congr 1
          change (r : ℝ) * ((r⁻¹ : ℚ) • w.1 - x) = w.1 + (q : ℝ) * x
          rw [Rat.smul_def]
          have hr0 : (r : ℝ) ≠ 0 := ne_of_gt hr_pos_r
          have hqeq : (q : ℝ) = -(r : ℝ) := by simp [r]
          rw [hqeq]
          push_cast
          field_simp [hr0]
          ring
        have hmul := mul_le_mul_of_nonneg_left hlow (le_of_lt hr_pos_r)
        have hr0 : (r : ℝ) ≠ 0 := ne_of_gt hr_pos_r
        have h1 : (r : ℝ) * ((r⁻¹ : ℚ) * m.φ w - f ((r⁻¹ • w).1 - x)) =
            m.φ w - f (w.1 + (q : ℝ) * x) := by
          rw [mul_sub, hscale]
          push_cast
          field_simp [hr0]
        rw [h1] at hmul
        have hqeq : (q : ℝ) = -(r : ℝ) := by simp [r]
        rw [hqeq] at hmul ⊢
        linarith
      · simp [m.hle w]
      · have hq_pos_r : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos
        have hup := hc_upper (q⁻¹ • w)
        rw [map_smul, Rat.smul_def] at hup
        have hscale : (q : ℝ) * f ((q⁻¹ • w).1 + x) = f (w.1 + (q : ℝ) * x) := by
          rw [← hsmul q hq_pos]
          congr 1
          change (q : ℝ) * ((q⁻¹ : ℚ) • w.1 + x) = w.1 + (q : ℝ) * x
          rw [Rat.smul_def]
          have hq0 : (q : ℝ) ≠ 0 := ne_of_gt hq_pos_r
          push_cast
          field_simp [hq0]
        have hmul := mul_le_mul_of_nonneg_left hup (le_of_lt hq_pos_r)
        have hq0 : (q : ℝ) ≠ 0 := ne_of_gt hq_pos_r
        have h1 : (q : ℝ) * (f ((q⁻¹ • w).1 + x) - (q⁻¹ : ℚ) * m.φ w) =
            f (w.1 + (q : ℝ) * x) - m.φ w := by
          rw [mul_sub, hscale]
          push_cast
          field_simp [hq0]
        rw [h1] at hmul
        linarith
    let m' : SublinearExt f := ⟨W', φ', hle'⟩
    have hm_le_m' : m ≤ m' := by
      refine ⟨le_sup_left, ?_⟩
      intro w
      change φ'fun ⟨w.1, Submodule.mem_sup_left w.2⟩ = m.φ w
      simpa using hφ'val ⟨w.1, Submodule.mem_sup_left w.2⟩ w 0 (by simp)
    have hm'_le_m : m' ≤ m := hm_max hm_le_m'
    have hxW' : x ∈ W' := Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton x))
    exact hx (hm'_le_m.1 hxW')
  let e : ℝ ≃ₗ[ℚ] m.W :=
    { toFun := fun x => ⟨x, by rw [hm_top]; trivial⟩
      invFun := fun w => w.1
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine ⟨m.φ.comp e.toLinearMap, ?_, ?_⟩
  · intro x
    exact m.hle (e x)
  · intro w
    exact hm_ge.2 w

private lemma exists_qlinear_separating {S : Set ℝ}
    (hS : AddSubsemigroup.closure S = ⊤)
    (hmin : ∀ T : Set ℝ, T ⊂ S → AddSubsemigroup.closure T ≠ ⊤)
    {s : ℝ} (hs : s ∈ S) :
    ∃ φ : ℝ →ₗ[ℚ] ℝ, φ s = 1 ∧ ∀ t ∈ S, t ≠ s → φ t ≤ 0 := by
  let H := AddSubsemigroup.closure (S \ {s})
  have hs0 : s ≠ 0 := fun h => zero_not_mem_of_minimal hS hmin (h ▸ hs)
  let C : Set ℝ := {x | ∃ q : ℚ, 0 < q ∧ ∃ h ∈ H, x = (q : ℝ) * h}
  have hH_sub_C : ∀ h ∈ H, h ∈ C := fun h hh => ⟨1, one_pos, h, hh, by simp⟩
  have hC_smul : ∀ q : ℚ, 0 < q → ∀ x ∈ C, (q : ℝ) * x ∈ C := by
    rintro q hq x ⟨r, hr, h, hh, rfl⟩
    exact ⟨q * r, mul_pos hq hr, h, hh, by push_cast; ring⟩
  have hC_add : ∀ x ∈ C, ∀ y ∈ C, x + y ∈ C := by
    rintro x ⟨q₁, hq₁, h₁, hh₁, rfl⟩ y ⟨q₂, hq₂, h₂, hh₂, rfl⟩
    have hn₁ : 0 < q₁.num := Rat.num_pos.mpr hq₁
    have hn₂ : 0 < q₂.num := Rat.num_pos.mpr hq₂
    set a₁ : ℕ := q₁.num.toNat * q₂.den
    set a₂ : ℕ := q₂.num.toNat * q₁.den
    set d : ℕ := q₁.den * q₂.den
    have ha₁ : 0 < a₁ := Nat.mul_pos (Int.pos_iff_toNat_pos.mp hn₁) q₂.den_pos
    have ha₂ : 0 < a₂ := Nat.mul_pos (Int.pos_iff_toNat_pos.mp hn₂) q₁.den_pos
    have hd : 0 < d := Nat.mul_pos q₁.den_pos q₂.den_pos
    have hmul_mem : ∀ (h : ℝ), h ∈ H → ∀ (n : ℕ), 0 < n → (n : ℝ) * h ∈ H := by
      intro h hh n hn
      induction n, hn using Nat.le_induction with
      | base => simpa using hh
      | succ k hk ih =>
        push_cast
        rw [add_mul, one_mul]
        exact H.add_mem ih hh
    refine ⟨(1 : ℚ) / (d : ℚ), by positivity, (a₁ : ℝ) * h₁ + (a₂ : ℝ) * h₂,
      H.add_mem (hmul_mem h₁ hh₁ a₁ ha₁) (hmul_mem h₂ hh₂ a₂ ha₂), ?_⟩
    have hq₁_eq : (q₁ : ℝ) = ((q₁.num.toNat : ℕ) : ℝ) / (q₁.den : ℝ) := by
      have h1 : (q₁.num.toNat : ℤ) = q₁.num := Int.toNat_of_nonneg (le_of_lt hn₁)
      calc (q₁ : ℝ) = (((q₁.num : ℚ) / (q₁.den : ℚ) : ℚ) : ℝ) := by rw [Rat.num_div_den]
        _ = ((q₁.num.toNat : ℕ) : ℝ) / (q₁.den : ℝ) := by rw [← h1]; push_cast; rfl
    have hq₂_eq : (q₂ : ℝ) = ((q₂.num.toNat : ℕ) : ℝ) / (q₂.den : ℝ) := by
      have h1 : (q₂.num.toNat : ℤ) = q₂.num := Int.toNat_of_nonneg (le_of_lt hn₂)
      calc (q₂ : ℝ) = (((q₂.num : ℚ) / (q₂.den : ℚ) : ℚ) : ℝ) := by rw [Rat.num_div_den]
        _ = ((q₂.num.toNat : ℕ) : ℝ) / (q₂.den : ℝ) := by rw [← h1]; push_cast; rfl
    have hd₁ : (q₁.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt q₁.den_pos)
    have hd₂ : (q₂.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt q₂.den_pos)
    rw [hq₁_eq, hq₂_eq]
    simp only [a₁, a₂, d]
    push_cast
    field_simp [hd₁, hd₂]
  have hneg_s_C : -s ∈ C := by
    obtain ⟨u, hu_neg, hu_mem⟩ := exists_neg_rat_mul_mem hS hmin hs
    refine ⟨(-u)⁻¹, inv_pos.mpr (neg_pos.mpr hu_neg), (u : ℝ) * s, hu_mem, ?_⟩
    have hu0 : (u : ℝ) ≠ 0 := by exact_mod_cast (ne_of_lt hu_neg)
    push_cast
    field_simp [hu0]
  have hs_not_C : s ∉ C := by
    rintro ⟨q, hq, h, hh, hEq⟩
    have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hq)
    have hh_eq : ((q⁻¹ : ℚ) : ℝ) * s = h := by
      push_cast
      rw [hEq]
      field_simp [hq0]
    exact no_pos_rat_mul_mem hS hmin hs q⁻¹ (inv_pos.mpr hq) (hh_eq ▸ hh)
  let I : ℝ → Set ℝ := fun x => {r : ℝ | ∃ q : ℚ, r = (q : ℝ) ∧ x - (q : ℝ) * s ∈ C}
  have hI_ne : ∀ x : ℝ, (I x).Nonempty := by
    intro x
    rcases mem_closure_split hS (s := s) x with hx | ⟨n, _, rfl⟩ | ⟨h, hh, n, _, rfl⟩
    · refine ⟨(1 : ℚ), 1, rfl, ?_⟩
      have heq : x - ((1 : ℚ) : ℝ) * s = x + (-s) := by simp [sub_eq_add_neg]
      rw [heq]
      exact hC_add x (hH_sub_C x hx) (-s) hneg_s_C
    · refine ⟨((n + 1 : ℕ) : ℚ), (n + 1 : ℕ), rfl, ?_⟩
      have heq : (n : ℝ) * s - (((n + 1 : ℕ) : ℚ) : ℝ) * s = -s := by push_cast; ring
      rw [heq]
      exact hneg_s_C
    · refine ⟨(n : ℚ), n, rfl, ?_⟩
      have heq : h + (n : ℝ) * s - ((n : ℚ) : ℝ) * s = h := by push_cast; ring
      rw [heq]
      exact hH_sub_C h hh
  have hI_bdd : ∀ x : ℝ, BddBelow (I x) := by
    intro x
    obtain ⟨_, q', rfl, hq'⟩ := hI_ne (-x)
    refine ⟨-(q' : ℝ), ?_⟩
    rintro _ ⟨q, rfl, hq⟩
    have hsum : -((q + q' : ℚ) : ℝ) * s ∈ C := by
      have heq : -((q + q' : ℚ) : ℝ) * s = (x - (q : ℝ) * s) + (-x - (q' : ℝ) * s) := by
        push_cast; ring
      rw [heq]
      exact hC_add _ hq _ hq'
    by_contra hlt
    push Not at hlt
    have hneg : q + q' < 0 := by
      have : (q : ℝ) + (q' : ℝ) < 0 := by linarith
      exact_mod_cast this
    have hpos : 0 < -(q + q') := neg_pos.mpr hneg
    have hsC : s ∈ C := by
      have := hC_smul (-(q + q'))⁻¹ (inv_pos.mpr hpos) _ hsum
      have h0 : (q : ℝ) + (q' : ℝ) ≠ 0 := by
        have : q + q' ≠ 0 := ne_of_lt hneg
        exact_mod_cast this
      have heq : (((-(q + q'))⁻¹ : ℚ) : ℝ) * (-((q + q' : ℚ) : ℝ) * s) = s := by
        push_cast
        field_simp [h0]
      rwa [heq] at this
    exact hs_not_C hsC
  let f : ℝ → ℝ := fun x => sInf (I x)
  have hf_add : ∀ x y, f (x + y) ≤ f x + f y := by
    intro x y
    have h1 : ∀ a ∈ I x, ∀ b ∈ I y, f (x + y) ≤ a + b := by
      rintro _ ⟨q₁, rfl, hq₁⟩ _ ⟨q₂, rfl, hq₂⟩
      apply csInf_le (hI_bdd (x + y))
      refine ⟨q₁ + q₂, by push_cast; rfl, ?_⟩
      have heq : (x + y) - ((q₁ + q₂ : ℚ) : ℝ) * s = (x - (q₁ : ℝ) * s) + (y - (q₂ : ℝ) * s) := by
        push_cast; ring
      rw [heq]
      exact hC_add _ hq₁ _ hq₂
    have h2 : ∀ a ∈ I x, f (x + y) - a ≤ f y := by
      intro a ha
      apply le_csInf (hI_ne y)
      intro b hb
      linarith [h1 a ha b hb]
    have h3 : f (x + y) - f y ≤ f x := by
      apply le_csInf (hI_ne x)
      intro a ha
      linarith [h2 a ha]
    linarith
  have hf_smul : ∀ q : ℚ, 0 < q → ∀ x, f ((q : ℝ) * x) = (q : ℝ) * f x := by
    intro q hq x
    have hq_r : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
    have hq0 : (q : ℝ) ≠ 0 := ne_of_gt hq_r
    have hset : I ((q : ℝ) * x) = (fun r => (q : ℝ) * r) '' (I x) := by
      ext r
      constructor
      · rintro ⟨p, rfl, hp⟩
        refine ⟨((q⁻¹ * p : ℚ) : ℝ), ⟨q⁻¹ * p, rfl, ?_⟩, ?_⟩
        · have := hC_smul q⁻¹ (inv_pos.mpr hq) _ hp
          have heq : ((q⁻¹ : ℚ) : ℝ) * ((q : ℝ) * x - (p : ℝ) * s) =
              x - ((q⁻¹ * p : ℚ) : ℝ) * s := by
            push_cast; field_simp [hq0]
          rwa [heq] at this
        · push_cast; field_simp [hq0]
      · rintro ⟨_, ⟨p, rfl, hp⟩, rfl⟩
        refine ⟨q * p, by push_cast; rfl, ?_⟩
        have := hC_smul q hq _ hp
        have heq : (q : ℝ) * (x - (p : ℝ) * s) = (q : ℝ) * x - ((q * p : ℚ) : ℝ) * s := by
          push_cast; ring
        rwa [heq] at this
    change sInf (I ((q : ℝ) * x)) = (q : ℝ) * sInf (I x)
    rw [hset]
    have hmono : Monotone (fun r : ℝ => (q : ℝ) * r) := fun _ _ h =>
      mul_le_mul_of_nonneg_left h (le_of_lt hq_r)
    apply le_antisymm
    · apply le_of_forall_pos_le_add
      intro ε hε
      have hlt : f x < f x + ε / (q : ℝ) := by linarith [div_pos hε hq_r]
      obtain ⟨r, hr, hrlt⟩ := exists_lt_of_csInf_lt (hI_ne x) hlt
      have hle1 : sInf ((fun r => (q : ℝ) * r) '' I x) ≤ (q : ℝ) * r :=
        csInf_le (hI_bdd ((q : ℝ) * x) |> fun h => by rwa [hset] at h) ⟨r, hr, rfl⟩
      have hle2 : (q : ℝ) * r ≤ (q : ℝ) * (f x + ε / (q : ℝ)) :=
        mul_le_mul_of_nonneg_left (le_of_lt hrlt) (le_of_lt hq_r)
      have hle3 : (q : ℝ) * (f x + ε / (q : ℝ)) = (q : ℝ) * f x + ε := by
        field_simp [hq0]
      linarith
    · apply le_csInf ((hI_ne x).image _)
      rintro _ ⟨r, hr, rfl⟩
      exact hmono (csInf_le (hI_bdd x) hr)
  have hf_H : ∀ h ∈ H, f h ≤ 0 := by
    intro h hh
    apply csInf_le (hI_bdd h)
    refine ⟨0, by simp, ?_⟩
    simpa using hH_sub_C h hh
  have hf_s : ∀ q : ℚ, (q : ℝ) ≤ f ((q : ℝ) * s) := by
    intro q
    apply le_csInf (hI_ne ((q : ℝ) * s))
    rintro _ ⟨p, rfl, hp⟩
    by_contra hlt
    push Not at hlt
    have hqp : 0 < q - p := by
      have : (p : ℝ) < (q : ℝ) := hlt
      have : p < q := by exact_mod_cast this
      linarith
    have hCqp : ((q - p : ℚ) : ℝ) * s ∈ C := by
      have heq : ((q - p : ℚ) : ℝ) * s = (q : ℝ) * s - (p : ℝ) * s := by push_cast; ring
      rwa [heq]
    have hsC : s ∈ C := by
      have := hC_smul (q - p)⁻¹ (inv_pos.mpr hqp) _ hCqp
      have h0 : ((q - p : ℚ) : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hqp)
      have heq : (((q - p)⁻¹ : ℚ) : ℝ) * (((q - p : ℚ) : ℝ) * s) = s := by
        push_cast; field_simp [h0]
      rwa [heq] at this
    exact hs_not_C hsC
  let W₀ : Submodule ℚ ℝ := Submodule.span ℚ {s}
  let φ₀ : W₀ →ₗ[ℚ] ℝ :=
    { toFun := fun w => w.1 / s
      map_add' := fun x y => by simp [add_div]
      map_smul' := fun q x => by
        change (q • x.1) / s = q • (x.1 / s)
        rw [Rat.smul_def, Rat.smul_def, mul_div_assoc] }
  have hφ₀ : ∀ w : W₀, φ₀ w ≤ f w := by
    intro w
    obtain ⟨q, hq⟩ := Submodule.mem_span_singleton.mp w.2
    have hw : w.1 = (q : ℝ) * s := by rw [← hq, Rat.smul_def]
    change w.1 / s ≤ f w.1
    rw [hw, mul_div_cancel_right₀ _ hs0]
    exact hf_s q
  obtain ⟨φ, hφ_le, hφ_ext⟩ := exists_qlinear_le_sublinear hf_add hf_smul W₀ φ₀ hφ₀
  refine ⟨φ, ?_, ?_⟩
  · have hsW : s ∈ W₀ := Submodule.subset_span (Set.mem_singleton s)
    have := hφ_ext ⟨s, hsW⟩
    change φ s = s / s at this
    rwa [div_self hs0] at this
  · intro t ht hts
    exact le_trans (hφ_le t) (hf_H t (AddSubsemigroup.subset_closure ⟨ht, hts⟩))

private lemma zmatrix_right_null :
    ∀ (n : ℕ) (B : Fin n → Fin n → ℝ) (c : Fin n → ℝ),
      0 < n →
      (∀ i, 0 < c i) →
      (∀ i j, i ≠ j → B i j ≤ 0) →
      (∀ j, ∑ i, c i * B i j = 0) →
      ∃ w : Fin n → ℝ, (∀ j, 0 ≤ w j) ∧ (∃ j, 0 < w j) ∧ (∀ i, ∑ j, B i j * w j = 0) := by
  intro n
  induction n with
  | zero => intro _ _ h; exact absurd h (lt_irrefl 0)
  | succ m ih =>
    cases m with
    | zero =>
      intro B c _ hc _ hcol
      have h0 : c 0 * B 0 0 = 0 := by simpa using hcol 0
      have hB0 : B 0 0 = 0 := (mul_eq_zero.mp h0).resolve_left (ne_of_gt (hc 0))
      refine ⟨fun _ => 1, fun _ => zero_le_one, ⟨0, zero_lt_one⟩, fun i => ?_⟩
      fin_cases i
      simp [hB0]
    | succ k =>
      intro B c _ hc hoff hcol
      set a : Fin (k + 2) := Fin.last (k + 1)
      by_cases hBaa : B a a = 0
      · have hcol_a := hcol a
        rw [Fin.sum_univ_castSucc] at hcol_a
        rw [hBaa, mul_zero, add_zero] at hcol_a
        have hall_zero : ∀ i : Fin (k + 1), B i.castSucc a = 0 := by
          intro i
          have hnonpos : ∀ j : Fin (k + 1), c j.castSucc * B j.castSucc a ≤ 0 := by
            intro j
            exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt (hc j.castSucc))
              (hoff j.castSucc a (Fin.castSucc_ne_last j))
          have hzero : c i.castSucc * B i.castSucc a = 0 := by
            by_contra hne
            have hlt : c i.castSucc * B i.castSucc a < 0 := lt_of_le_of_ne (hnonpos i) hne
            have hsum_lt : ∑ j : Fin (k + 1), c j.castSucc * B j.castSucc a < ∑ _j : Fin (k + 1), (0 : ℝ) :=
              Finset.sum_lt_sum (fun j _ => hnonpos j) ⟨i, Finset.mem_univ i, hlt⟩
            simp at hsum_lt
            linarith
          exact (mul_eq_zero.mp hzero).resolve_left (ne_of_gt (hc i.castSucc))
        refine ⟨fun j => if j = a then 1 else 0,
          fun j => by dsimp only; split_ifs <;> norm_num,
          ⟨a, by simp⟩,
          fun i => ?_⟩
        rw [Finset.sum_eq_single a]
        · simp only [↓reduceIte, mul_one]
          refine Fin.lastCases hBaa (fun j => hall_zero j) i
        · intro j _ hja; simp [hja]
        · intro ha; exact absurd (Finset.mem_univ a) ha
      · have hBaa_pos : 0 < B a a := by
          have hcol_a := hcol a
          rw [Fin.sum_univ_castSucc] at hcol_a
          have hsum_nonpos : ∑ j : Fin (k + 1), c j.castSucc * B j.castSucc a ≤ 0 :=
            Finset.sum_nonpos fun j _ =>
              mul_nonpos_of_nonneg_of_nonpos (le_of_lt (hc j.castSucc))
                (hoff j.castSucc a (Fin.castSucc_ne_last j))
          have hnonneg : 0 ≤ c a * B a a := by linarith
          have hBaa_nonneg : 0 ≤ B a a := nonneg_of_mul_nonneg_right hnonneg (hc a)
          exact lt_of_le_of_ne hBaa_nonneg (Ne.symm hBaa)
        let B' : Fin (k + 1) → Fin (k + 1) → ℝ :=
          fun i j => B i.castSucc j.castSucc - B i.castSucc a * B a j.castSucc / B a a
        let c' : Fin (k + 1) → ℝ := fun i => c i.castSucc
        have hoff' : ∀ i j : Fin (k + 1), i ≠ j → B' i j ≤ 0 := by
          intro i j hij
          dsimp [B']
          have h1 : B i.castSucc j.castSucc ≤ 0 :=
            hoff i.castSucc j.castSucc (fun h => hij (Fin.castSucc_injective _ h))
          have h2 : B i.castSucc a ≤ 0 := hoff i.castSucc a (Fin.castSucc_ne_last i)
          have h3 : B a j.castSucc ≤ 0 := hoff a j.castSucc (Fin.castSucc_ne_last j).symm
          have h4 : 0 ≤ B i.castSucc a * B a j.castSucc / B a a :=
            div_nonneg (mul_nonneg_of_nonpos_of_nonpos h2 h3) (le_of_lt hBaa_pos)
          linarith
        have hcol' : ∀ j : Fin (k + 1), ∑ i : Fin (k + 1), c' i * B' i j = 0 := by
          intro j
          dsimp [B', c']
          have hsplit : ∑ i : Fin (k + 1), c i.castSucc *
              (B i.castSucc j.castSucc - B i.castSucc a * B a j.castSucc / B a a) =
            (∑ i : Fin (k + 1), c i.castSucc * B i.castSucc j.castSucc) -
            (∑ i : Fin (k + 1), c i.castSucc * B i.castSucc a) * (B a j.castSucc / B a a) := by
            rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
            congr 1; ext i; ring
          rw [hsplit]
          have hj := hcol j.castSucc
          rw [Fin.sum_univ_castSucc] at hj
          have ha := hcol a
          rw [Fin.sum_univ_castSucc] at ha
          have h1 : ∑ i : Fin (k + 1), c i.castSucc * B i.castSucc j.castSucc =
              -(c a * B a j.castSucc) := by linarith
          have h2 : ∑ i : Fin (k + 1), c i.castSucc * B i.castSucc a =
              -(c a * B a a) := by linarith
          rw [h1, h2]
          field_simp [hBaa]
          ring
        obtain ⟨w', hw'_nonneg, ⟨j₀, hj₀⟩, hw'_null⟩ :=
          ih B' c' (Nat.succ_pos k) (fun i => hc i.castSucc) hoff' hcol'
        let wa : ℝ := -(∑ j : Fin (k + 1), B a j.castSucc * w' j) / B a a
        let w : Fin (k + 2) → ℝ := Fin.lastCases wa w'
        have hwa_nonneg : 0 ≤ wa := by
          dsimp [wa]
          have hsum_nonpos : ∑ j : Fin (k + 1), B a j.castSucc * w' j ≤ 0 :=
            Finset.sum_nonpos fun j _ =>
              mul_nonpos_of_nonpos_of_nonneg (hoff a j.castSucc (Fin.castSucc_ne_last j).symm)
                (hw'_nonneg j)
          exact div_nonneg (neg_nonneg.mpr hsum_nonpos) (le_of_lt hBaa_pos)
        refine ⟨w, ?_, ⟨j₀.castSucc, by simpa [w] using hj₀⟩, ?_⟩
        · intro j
          refine Fin.lastCases (by simpa [w] using hwa_nonneg) (fun j' => by simpa [w] using hw'_nonneg j') j
        · intro i
          rw [Fin.sum_univ_castSucc]
          simp only [w, Fin.lastCases_castSucc, Fin.lastCases_last]
          refine Fin.lastCases ?_ (fun i' => ?_) i
          · dsimp [wa, a]
            have hBaa' : B (Fin.last (k + 1)) (Fin.last (k + 1)) ≠ 0 := hBaa
            field_simp [hBaa']
            ring
          · have hnull := hw'_null i'
            dsimp [B'] at hnull
            dsimp [wa, a]
            have hrearr : ∑ j : Fin (k + 1), B i'.castSucc j.castSucc * w' j +
                B i'.castSucc (Fin.last (k + 1)) *
                  (-(∑ j : Fin (k + 1), B (Fin.last (k + 1)) j.castSucc * w' j) /
                    B (Fin.last (k + 1)) (Fin.last (k + 1))) =
                ∑ j : Fin (k + 1), (B i'.castSucc j.castSucc -
                  B i'.castSucc (Fin.last (k + 1)) * B (Fin.last (k + 1)) j.castSucc /
                    B (Fin.last (k + 1)) (Fin.last (k + 1))) * w' j := by
              rw [mul_div_assoc', mul_neg, Finset.mul_sum, neg_div, Finset.sum_div,
                ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
              congr 1; ext j; ring
            rw [hrearr]
            exact hnull

private lemma rat_not_subset_fg_addSubgroup (s : Finset ℝ) :
    ¬ (∀ q : ℚ, (q : ℝ) ∈ AddSubgroup.closure (s : Set ℝ)) := by
  intro hall
  let M : Submodule ℤ ℝ := Submodule.span ℤ (s : Set ℝ)
  have hcl_le : AddSubgroup.closure (s : Set ℝ) ≤ M.toAddSubgroup := by
    rw [AddSubgroup.closure_le]
    exact Submodule.subset_span
  let f : ℚ →ₗ[ℤ] ℝ := (Algebra.linearMap ℚ ℝ).restrictScalars ℤ
  have hf_inj : Function.Injective f := Rat.cast_injective
  have hrange_le : LinearMap.range f ≤ M := by
    rintro _ ⟨q, rfl⟩
    exact hcl_le (hall q)
  have : Module.Finite ℤ M := Module.Finite.span_of_finite ℤ s.finite_toSet
  have : IsNoetherian ℤ M := isNoetherian_of_isNoetherianRing_of_finite ℤ M
  have hQ_fg : (LinearMap.range f).FG := by
    have h1 : ((LinearMap.range f).comap M.subtype).FG := IsNoetherian.noetherian _
    have h2 : ((LinearMap.range f).comap M.subtype).map M.subtype = LinearMap.range f :=
      Submodule.map_comap_eq_of_le (by simpa using hrange_le)
    rw [← h2]
    exact h1.map M.subtype
  have htop_fg : (⊤ : Submodule ℤ ℚ).FG := by
    obtain ⟨t, ht⟩ := hQ_fg
    have ht_sub : ∀ x ∈ t, ∃ q : ℚ, f q = x := by
      intro x hx
      have : x ∈ LinearMap.range f := by rw [← ht]; exact Submodule.subset_span hx
      exact this
    classical
    let u : Finset ℚ := t.attach.image fun x => Classical.choose (ht_sub x.1 x.2)
    refine ⟨u, ?_⟩
    rw [eq_top_iff]
    intro q _
    have hfq : f q ∈ Submodule.span ℤ (t : Set ℝ) := by rw [ht]; exact ⟨q, rfl⟩
    have hfu : Submodule.span ℤ (t : Set ℝ) = (Submodule.span ℤ (u : Set ℚ)).map f := by
      rw [Submodule.map_span]
      congr 1
      ext x
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, u, Finset.mem_attach, true_and,
        Subtype.exists]
      constructor
      · intro hx
        exact ⟨Classical.choose (ht_sub x hx), ⟨x, hx, rfl⟩, Classical.choose_spec (ht_sub x hx)⟩
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
        rwa [Classical.choose_spec (ht_sub y hy)]
    rw [hfu] at hfq
    rcases hfq with ⟨q', hq', hqq'⟩
    rwa [hf_inj hqq'] at hq'
  obtain ⟨u, hu⟩ := htop_fg
  set D : ℕ := ∏ x ∈ u, x.den
  have hD_pos : 0 < D := Finset.prod_pos fun x _ => x.den_pos
  have hD_int : ∀ q ∈ Submodule.span ℤ (u : Set ℚ), ∃ k : ℤ, (D : ℚ) * q = (k : ℚ) := by
    intro q hq
    induction hq using Submodule.span_induction with
    | mem x hx =>
      have hdvd : x.den ∣ D := Finset.dvd_prod_of_mem (fun y : ℚ => y.den) hx
      obtain ⟨m, hm⟩ := hdvd
      refine ⟨(m : ℤ) * x.num, ?_⟩
      have hx_eq : (x.den : ℚ) * x = (x.num : ℚ) := by
        rw [← Rat.mul_den_eq_num, mul_comm]
      rw [hm]
      push_cast
      calc ((x.den : ℚ) * (m : ℚ)) * x = (m : ℚ) * ((x.den : ℚ) * x) := by ring
        _ = (m : ℚ) * (x.num : ℚ) := by rw [hx_eq]
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ ihx ihy =>
      rcases ihx with ⟨kx, hkx⟩
      rcases ihy with ⟨ky, hky⟩
      exact ⟨kx + ky, by rw [mul_add, hkx, hky]; push_cast; ring⟩
    | smul a x _ ihx =>
      rcases ihx with ⟨kx, hkx⟩
      refine ⟨a * kx, ?_⟩
      rw [zsmul_eq_mul]
      push_cast
      calc (D : ℚ) * ((a : ℚ) * x) = (a : ℚ) * ((D : ℚ) * x) := by ring
        _ = (a : ℚ) * (kx : ℚ) := by rw [hkx]
  have hq_mem : (1 / (2 * (D : ℚ))) ∈ Submodule.span ℤ (u : Set ℚ) := by
    rw [hu]; trivial
  obtain ⟨k, hk⟩ := hD_int _ hq_mem
  have hD0 : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hD_pos)
  have h12 : (1 : ℚ) / 2 = (k : ℚ) := by
    have : (D : ℚ) * (1 / (2 * (D : ℚ))) = 1 / 2 := by field_simp [hD0]
    linarith
  have h2k : (2 * k : ℤ) = 1 := by
    have : (2 : ℚ) * (k : ℚ) = 1 := by linarith
    exact_mod_cast this
  omega

private lemma mem_closure_finset_sum {S : Set ℝ} {x : ℝ}
    (hx : x ∈ AddSubsemigroup.closure S) :
    ∃ (F : Finset ℝ) (m : ℝ → ℕ), (↑F : Set ℝ) ⊆ S ∧ F.Nonempty ∧
      (∀ u ∈ F, 0 < m u) ∧ x = ∑ u ∈ F, (m u : ℝ) * u := by
  classical
  induction hx using AddSubsemigroup.closure_induction with
  | mem y hy =>
    refine ⟨{y}, fun _ => 1, ?_, Finset.singleton_nonempty y, fun _ _ => Nat.one_pos, ?_⟩
    · simp [hy]
    · simp
  | add y z _ _ ihy ihz =>
    rcases ihy with ⟨F₁, m₁, hF₁, hne₁, hm₁, rfl⟩
    rcases ihz with ⟨F₂, m₂, hF₂, _, hm₂, rfl⟩
    refine ⟨F₁ ∪ F₂, fun u => (if u ∈ F₁ then m₁ u else 0) + (if u ∈ F₂ then m₂ u else 0),
      ?_, hne₁.mono Finset.subset_union_left, ?_, ?_⟩
    · rw [Finset.coe_union]; exact Set.union_subset hF₁ hF₂
    · intro u hu
      rcases Finset.mem_union.mp hu with h1 | h2
      · have := hm₁ u h1; simp [h1]; omega
      · have := hm₂ u h2; simp [h2]; omega
    · have hsum1 : ∑ u ∈ F₁ ∪ F₂, ((if u ∈ F₁ then m₁ u else 0 : ℕ) : ℝ) * u =
          ∑ u ∈ F₁, (m₁ u : ℝ) * u := by
        rw [← Finset.sum_subset Finset.subset_union_left]
        · apply Finset.sum_congr rfl; intro u hu; simp [hu]
        · intro u _ hu; simp [hu]
      have hsum2 : ∑ u ∈ F₁ ∪ F₂, ((if u ∈ F₂ then m₂ u else 0 : ℕ) : ℝ) * u =
          ∑ u ∈ F₂, (m₂ u : ℝ) * u := by
        rw [← Finset.sum_subset Finset.subset_union_right]
        · apply Finset.sum_congr rfl; intro u hu; simp [hu]
        · intro u _ hu; simp [hu]
      rw [← hsum1, ← hsum2, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro u _
      push_cast
      ring

end OMA.S_mo_430441_proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_430441.main) := by
  classical
  rintro ⟨S, hS, hmin⟩
  have hS_ne : S.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    subst h
    have h1 : (1 : ℝ) ∈ AddSubsemigroup.closure (∅ : Set ℝ) := by rw [hS]; trivial
    rw [AddSubsemigroup.closure_empty] at h1
    exact h1
  obtain ⟨s₀, hs₀⟩ := hS_ne
  have hneg_mem : -s₀ ∈ AddSubsemigroup.closure S := by rw [hS]; trivial
  obtain ⟨F₁, m₁, hF₁_sub, _, hm₁_pos, hneg_eq⟩ :=
    OMA.S_mo_430441_proof.mem_closure_finset_sum hneg_mem
  let F : Finset ℝ := insert s₀ F₁
  let c : ℝ → ℕ := fun u => (if u = s₀ then 1 else 0) + (if u ∈ F₁ then m₁ u else 0)
  have hF_sub : (↑F : Set ℝ) ⊆ S := by
    rw [Finset.coe_insert]
    exact Set.insert_subset hs₀ hF₁_sub
  have hF_ne : F.Nonempty := Finset.insert_nonempty s₀ F₁
  have hc_pos : ∀ u ∈ F, 0 < (c u : ℝ) := by
    intro u hu
    have hnat : 0 < c u := by
      dsimp [c]
      rcases Finset.mem_insert.mp hu with rfl | h1
      · simp
      · have := hm₁_pos u h1; simp [h1]; omega
    exact_mod_cast hnat
  have hsum_zero : ∑ u ∈ F, (c u : ℝ) * u = 0 := by
    have h1 : ∑ u ∈ F, ((if u = s₀ then 1 else 0 : ℕ) : ℝ) * u = s₀ := by
      rw [Finset.sum_eq_single s₀]
      · simp
      · intro u _ hus; simp [hus]
      · intro h; exact absurd (Finset.mem_insert_self s₀ F₁) h
    have h2 : ∑ u ∈ F, ((if u ∈ F₁ then m₁ u else 0 : ℕ) : ℝ) * u = -s₀ := by
      rw [hneg_eq, ← Finset.sum_subset (Finset.subset_insert s₀ F₁)]
      · apply Finset.sum_congr rfl; intro u hu; simp [hu]
      · intro u _ hu; simp [hu]
    have h3 : ∑ u ∈ F, (c u : ℝ) * u =
        (∑ u ∈ F, ((if u = s₀ then 1 else 0 : ℕ) : ℝ) * u) +
        (∑ u ∈ F, ((if u ∈ F₁ then m₁ u else 0 : ℕ) : ℝ) * u) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro u _
      dsimp [c]
      push_cast; ring
    rw [h3, h1, h2, add_neg_cancel]
  have hsep : ∀ u : F, ∃ φ : ℝ →ₗ[ℚ] ℝ, φ u.1 = 1 ∧ ∀ t ∈ S, t ≠ u.1 → φ t ≤ 0 :=
    fun u => OMA.S_mo_430441_proof.exists_qlinear_separating hS hmin (hF_sub u.2)
  let φ : F → (ℝ →ₗ[ℚ] ℝ) := fun u => Classical.choose (hsep u)
  have hφ_one : ∀ u : F, φ u u.1 = 1 := fun u => (Classical.choose_spec (hsep u)).1
  have hφ_nonpos : ∀ (u : F) (t : ℝ), t ∈ S → t ≠ u.1 → φ u t ≤ 0 :=
    fun u => (Classical.choose_spec (hsep u)).2
  let e : Fin F.card ≃ F := F.equivFin.symm
  let B : Fin F.card → Fin F.card → ℝ := fun i j => φ (e j) (e i).1
  let c' : Fin F.card → ℝ := fun i => (c (e i).1 : ℝ)
  have hcard_pos : 0 < F.card := Finset.card_pos.mpr hF_ne
  have hc'_pos : ∀ i, 0 < c' i := fun i => hc_pos (e i).1 (e i).2
  have hB_off : ∀ i j, i ≠ j → B i j ≤ 0 := by
    intro i j hij
    have hne : (e i).1 ≠ (e j).1 := fun h => hij (e.injective (Subtype.ext h))
    exact hφ_nonpos (e j) (e i).1 (hF_sub (e i).2) hne
  have hB_col : ∀ j, ∑ i, c' i * B i j = 0 := by
    intro j
    have hmap : φ (e j) (∑ u ∈ F, (c u : ℝ) * u) = 0 := by rw [hsum_zero, map_zero]
    rw [map_sum] at hmap
    have hterm : ∀ u ∈ F, φ (e j) ((c u : ℝ) * u) = (c u : ℝ) * φ (e j) u := by
      intro u _
      have hsmul : (c u : ℝ) * u = (c u : ℚ) • u := by rw [Rat.smul_def]; push_cast; rfl
      rw [hsmul, map_smul, Rat.smul_def]
      push_cast; rfl
    rw [Finset.sum_congr rfl hterm] at hmap
    have hequiv : ∑ i : Fin F.card, c' i * B i j = ∑ u ∈ F, (c u : ℝ) * φ (e j) u := by
      rw [← Finset.sum_attach F]
      exact Equiv.sum_comp e (fun u : F => (c u.1 : ℝ) * φ (e j) u.1)
    rw [hequiv]
    exact hmap
  obtain ⟨w, hw_nonneg, ⟨j₀, hj₀_pos⟩, hw_null⟩ :=
    OMA.S_mo_430441_proof.zmatrix_right_null F.card B c' hcard_pos hc'_pos hB_off hB_col
  let ψ : ℝ →+ ℝ :=
    { toFun := fun x => ∑ j : Fin F.card, w j * φ (e j) x
      map_zero' := by simp
      map_add' := fun x y => by
        simp only [map_add, mul_add, Finset.sum_add_distrib] }
  have hψ_S : ∀ s ∈ S, ψ s ≤ 0 := by
    intro s hs
    by_cases hsF : s ∈ F
    · set i : Fin F.card := e.symm ⟨s, hsF⟩
      have hei : (e i).1 = s := by simp [i]
      change ∑ j : Fin F.card, w j * φ (e j) s ≤ 0
      rw [← hei]
      have h := hw_null i
      have heq : ∑ j : Fin F.card, w j * φ (e j) (e i).1 = ∑ j : Fin F.card, B i j * w j := by
        apply Finset.sum_congr rfl; intro j _; dsimp [B]; ring
      rw [heq, h]
    · change ∑ j : Fin F.card, w j * φ (e j) s ≤ 0
      exact Finset.sum_nonpos fun j _ =>
        mul_nonpos_of_nonneg_of_nonpos (hw_nonneg j)
          (hφ_nonpos (e j) s hs (fun h => hsF (h ▸ (e j).2)))
  have hψ_all_le : ∀ x : ℝ, ψ x ≤ 0 := by
    intro x
    have hx : x ∈ AddSubsemigroup.closure S := by rw [hS]; trivial
    induction hx using AddSubsemigroup.closure_induction with
    | mem y hy => exact hψ_S y hy
    | add y z _ _ ihy ihz => rw [map_add]; linarith
  have hψ_zero : ∀ x : ℝ, ψ x = 0 := by
    intro x
    have h1 := hψ_all_le x
    have h2 := hψ_all_le (-x)
    rw [map_neg] at h2
    linarith
  have hφ₀_zero : ∀ s ∈ S, s ∉ F → φ (e j₀) s = 0 := by
    intro s hs hsF
    have hsum := hψ_zero s
    change ∑ j : Fin F.card, w j * φ (e j) s = 0 at hsum
    have hnonpos : ∀ j : Fin F.card, w j * φ (e j) s ≤ 0 := fun j =>
      mul_nonpos_of_nonneg_of_nonpos (hw_nonneg j)
        (hφ_nonpos (e j) s hs (fun h => hsF (h ▸ (e j).2)))
    have hzero : w j₀ * φ (e j₀) s = 0 := by
      by_contra hne
      have hlt : w j₀ * φ (e j₀) s < 0 := lt_of_le_of_ne (hnonpos j₀) hne
      have hsum_lt : ∑ j : Fin F.card, w j * φ (e j) s < ∑ _j : Fin F.card, (0 : ℝ) :=
        Finset.sum_lt_sum (fun j _ => hnonpos j) ⟨j₀, Finset.mem_univ j₀, hlt⟩
      simp at hsum_lt
      linarith
    exact (mul_eq_zero.mp hzero).resolve_left (ne_of_gt hj₀_pos)
  let G := AddSubgroup.closure ((F.image (φ (e j₀)) : Finset ℝ) : Set ℝ)
  have hφ₀_mem : ∀ x : ℝ, φ (e j₀) x ∈ G := by
    intro x
    have hx : x ∈ AddSubsemigroup.closure S := by rw [hS]; trivial
    induction hx using AddSubsemigroup.closure_induction with
    | mem y hy =>
      by_cases hyF : y ∈ F
      · exact AddSubgroup.subset_closure (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hyF))
      · rw [hφ₀_zero y hy hyF]
        exact G.zero_mem
    | add y z _ _ ihy ihz =>
      rw [map_add]
      exact G.add_mem ihy ihz
  apply OMA.S_mo_430441_proof.rat_not_subset_fg_addSubgroup (F.image (φ (e j₀)))
  intro q
  have h1 := hφ₀_mem (q • (e j₀).1)
  rw [map_smul, hφ_one (e j₀), Rat.smul_def, mul_one] at h1
  exact h1
