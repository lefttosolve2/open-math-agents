import OMAStatements.S_mo_356846

namespace OMA.P_mo_356846

open OMA.S_mo_356846

/-! ### Section 1: Basic properties of `AdInvariantInnerProduct` and Gram–Schmidt -/

private lemma B_self_nonneg {L : Type} [LieRing L] [LieAlgebra ℝ L]
    (I : AdInvariantInnerProduct L) (x : L) : 0 ≤ I.B x x := by
  by_cases hx : x = 0
  · subst hx
    simp
  · exact le_of_lt (I.pos_def x hx)

private lemma B_self_eq_zero_iff {L : Type} [LieRing L] [LieAlgebra ℝ L]
    (I : AdInvariantInnerProduct L) (x : L) : I.B x x = 0 ↔ x = 0 := by
  constructor
  · intro h
    by_contra hx
    have hpos := I.pos_def x hx
    linarith
  · intro hx
    subst hx
    simp

private lemma B_ad_skew {L : Type} [LieRing L] [LieAlgebra ℝ L]
    (I : AdInvariantInnerProduct L) (x y z : L) :
    I.B y ⁅x, z⁆ = - I.B ⁅x, y⁆ z := by
  linarith [I.ad_inv x y z]

private lemma B_bracket_self_eq_zero {L : Type} [LieRing L] [LieAlgebra ℝ L]
    (I : AdInvariantInnerProduct L) (x v : L) :
    I.B ⁅x, v⁆ v = 0 := by
  have h1 := I.ad_inv x v v
  have h2 := I.symm v ⁅x, v⁆
  linarith

/-- Elementary Gram–Schmidt orthogonal decomposition onto the span of a finite list. -/
private lemma exists_orth_decomp_list {L : Type} [LieRing L] [LieAlgebra ℝ L]
    (I : AdInvariantInnerProduct L) (xs : List L) :
    ∀ y : L, ∃ h ∈ Submodule.span ℝ {a : L | a ∈ xs},
      ∀ z ∈ Submodule.span ℝ {a : L | a ∈ xs}, I.B z (y - h) = 0 := by
  induction xs with
  | nil =>
    intro y
    refine ⟨0, Submodule.zero_mem _, ?_⟩
    intro z hz
    have hbot : Submodule.span ℝ {a : L | a ∈ ([] : List L)} = ⊥ := by
      simp
    rw [hbot, Submodule.mem_bot] at hz
    subst hz
    simp
  | cons x xs ih =>
    intro y
    set S : Submodule ℝ L := Submodule.span ℝ {a : L | a ∈ xs}
    set T : Submodule ℝ L := Submodule.span ℝ {a : L | a ∈ x :: xs}
    have hST : S ≤ T := by
      apply Submodule.span_mono
      intro a ha
      exact List.mem_cons_of_mem x ha
    have hxT : x ∈ T := Submodule.subset_span (List.mem_cons_self)
    obtain ⟨px, hpxS, hpx_orth⟩ := ih x
    obtain ⟨py, hpyS, hpy_orth⟩ := ih y
    set x' : L := x - px
    by_cases hx' : x' = 0
    · have hxS : x ∈ S := by
        have hEq : x = px := sub_eq_zero.mp hx'
        rw [hEq]
        exact hpxS
      have hTS : T ≤ S := by
        rw [Submodule.span_le]
        intro a ha
        rcases List.mem_cons.mp ha with rfl | hmem
        · exact hxS
        · exact Submodule.subset_span hmem
      refine ⟨py, hST hpyS, ?_⟩
      intro z hz
      exact hpy_orth z (hTS hz)
    · have hx'pos : 0 < I.B x' x' := I.pos_def x' hx'
      have hx'ne : I.B x' x' ≠ 0 := ne_of_gt hx'pos
      set y' : L := y - py
      set c : ℝ := I.B x' y' / I.B x' x'
      set h : L := py + c • x'
      have hx'T : x' ∈ T := Submodule.sub_mem _ hxT (hST hpxS)
      have hhT : h ∈ T := Submodule.add_mem _ (hST hpyS) (Submodule.smul_mem _ c hx'T)
      have hyh : y - h = y' - c • x' := by
        dsimp [h, y']
        abel
      have horth_S : ∀ s ∈ S, I.B s (y - h) = 0 := by
        intro s hs
        rw [hyh, map_sub, map_smul, smul_eq_mul]
        rw [hpy_orth s hs, hpx_orth s hs, mul_zero, sub_zero]
      have horth_x' : I.B x' (y - h) = 0 := by
        rw [hyh, map_sub, map_smul, smul_eq_mul]
        dsimp [c]
        rw [div_mul_cancel₀ _ hx'ne, sub_self]
      have horth_x : I.B x (y - h) = 0 := by
        have hxdecomp : x = x' + px := by
          dsimp [x']
          abel
        rw [hxdecomp, map_add, LinearMap.add_apply, horth_x', horth_S px hpxS, add_zero]
      refine ⟨h, hhT, ?_⟩
      intro z hz
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
      · intro a ha
        rcases List.mem_cons.mp ha with rfl | hmem
        · exact horth_x
        · exact horth_S a (Submodule.subset_span hmem)
      · simp
      · intro a b _ _ ha hb
        rw [map_add, LinearMap.add_apply, ha, hb, add_zero]
      · intro r a _ ha
        rw [map_smul, LinearMap.smul_apply, smul_eq_mul, ha, mul_zero]

/-- Any codimension-1 subspace `H = ker φ` of a finite-dimensional real vector space
is spanned by a finite list. -/
private lemma exists_list_span_of_ker {L : Type} [AddCommGroup L] [Module ℝ L] [Module.Finite ℝ L]
    (H : Submodule ℝ L) (φ : L →ₗ[ℝ] ℝ) (hφ : φ ≠ 0) (hker : LinearMap.ker φ = H) :
    ∃ xs : List L, Submodule.span ℝ {a : L | a ∈ xs} = H := by
  have hex : ∃ u₀ : L, φ u₀ ≠ 0 := by
    by_contra h
    push Not at h
    apply hφ
    ext x
    exact h x
  obtain ⟨u₀, hu₀⟩ := hex
  set u : L := (φ u₀)⁻¹ • u₀
  have hφu : φ u = 1 := by
    dsimp [u]
    rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hu₀]
  let pH : L →ₗ[ℝ] L := LinearMap.id - φ.smulRight u
  have hpH_mem : ∀ x : L, pH x ∈ H := by
    intro x
    rw [← hker, LinearMap.mem_ker]
    simp [pH, hφu]
  have hpH_eq : ∀ h ∈ H, pH h = h := by
    intro h hh
    rw [← hker, LinearMap.mem_ker] at hh
    simp [pH, hh]
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := ℝ) (M := L)
  refine ⟨S.toList.map pH, ?_⟩
  apply le_antisymm
  · rw [Submodule.span_le]
    intro a ha
    rcases List.mem_map.mp ha with ⟨s, _, rfl⟩
    exact hpH_mem s
  · intro h hh
    have htop : h ∈ Submodule.span ℝ (S : Set L) := by
      rw [hS]
      trivial
    have hmap : pH h ∈ Submodule.map pH (Submodule.span ℝ (S : Set L)) :=
      ⟨h, htop, rfl⟩
    rw [Submodule.map_span] at hmap
    rw [hpH_eq h hh] at hmap
    have hset : pH '' (S : Set L) = {a : L | a ∈ S.toList.map pH} := by
      ext a
      simp [List.mem_map]
    rw [← hset]
    exact hmap

/-! ### Section 2: Part 1 — Automatic centrality, idealness & direct-sum splitting -/

private lemma part1
    (L : Type) [LieRing L] [LieAlgebra ℝ L] [Module.Finite ℝ L]
    (I : AdInvariantInnerProduct L) (H : LieSubalgebra ℝ L)
    (hcodim : ∃ φ : L →ₗ[ℝ] ℝ, φ ≠ 0 ∧ LinearMap.ker φ = (H : Submodule ℝ L)) :
    IsCompl (H : Submodule ℝ L) (orthComp I H) ∧
    (∃ v ∈ orthComp I H, v ≠ 0 ∧ orthComp I H = Submodule.span ℝ {v}) ∧
    (∀ v ∈ orthComp I H, v ∈ LieAlgebra.center ℝ L) ∧
    (∀ x : L, ∀ h ∈ H, ⁅x, h⁆ ∈ H) ∧
    (∀ x y : L, ⁅x, y⁆ ∈ H) := by
  obtain ⟨φ, hφ, hker⟩ := hcodim
  have hex : ∃ u₀ : L, φ u₀ ≠ 0 := by
    by_contra h
    push Not at h
    apply hφ
    ext x
    exact h x
  obtain ⟨u₀, hu₀⟩ := hex
  set u : L := (φ u₀)⁻¹ • u₀
  have hφu : φ u = 1 := by
    dsimp [u]
    rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hu₀]
  obtain ⟨xs, hxs⟩ := exists_list_span_of_ker (H : Submodule ℝ L) φ hφ hker
  obtain ⟨h₀, hh₀_span, hh₀_orth⟩ := exists_orth_decomp_list I xs u
  have hh₀ : h₀ ∈ H := by
    rw [hxs] at hh₀_span
    exact hh₀_span
  set v : L := u - h₀
  have hv_orth : v ∈ orthComp I H := by
    intro x hx
    have hx_span : x ∈ Submodule.span ℝ {a : L | a ∈ xs} := by
      rw [hxs]
      exact hx
    exact hh₀_orth x hx_span
  have hφh₀ : φ h₀ = 0 := by
    have : h₀ ∈ LinearMap.ker φ := by
      rw [hker]
      exact hh₀
    exact this
  have hφv : φ v = 1 := by
    dsimp [v]
    rw [map_sub, hφu, hφh₀, sub_zero]
  have hv_ne : v ≠ 0 := by
    intro hv0
    rw [hv0, map_zero] at hφv
    norm_num at hφv
  have hdisj : Disjoint (H : Submodule ℝ L) (orthComp I H) := by
    rw [Submodule.disjoint_def]
    intro x hxH hxO
    have h0 : I.B x x = 0 := hxO x hxH
    exact (B_self_eq_zero_iff I x).mp h0
  have hdecomp : ∀ x : L, x - φ x • v ∈ H := by
    intro x
    have hmem : x - φ x • v ∈ LinearMap.ker φ := by
      rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, hφv, mul_one, sub_self]
    rw [hker] at hmem
    exact hmem
  have hcodisj : Codisjoint (H : Submodule ℝ L) (orthComp I H) := by
    rw [Submodule.codisjoint_iff_exists_add_eq]
    intro x
    refine ⟨x - φ x • v, φ x • v, hdecomp x, Submodule.smul_mem _ (φ x) hv_orth, ?_⟩
    abel
  have hcompl : IsCompl (H : Submodule ℝ L) (orthComp I H) := ⟨hdisj, hcodisj⟩
  have horth_eq : orthComp I H = Submodule.span ℝ {v} := by
    apply le_antisymm
    · intro w hw
      have hdiffH : w - φ w • v ∈ H := hdecomp w
      have hdiffO : w - φ w • v ∈ orthComp I H :=
        Submodule.sub_mem _ hw (Submodule.smul_mem _ (φ w) hv_orth)
      have hzero : w - φ w • v = 0 := by
        have hinf : w - φ w • v ∈ (H : Submodule ℝ L) ⊓ orthComp I H := ⟨hdiffH, hdiffO⟩
        rw [hdisj.eq_bot, Submodule.mem_bot] at hinf
        exact hinf
      have hw_eq : w = φ w • v := sub_eq_zero.mp hzero
      rw [hw_eq, Submodule.mem_span_singleton]
      exact ⟨φ w, rfl⟩
    · rw [Submodule.span_singleton_le_iff_mem]
      exact hv_orth
  have hbr_H_v : ∀ h ∈ H, ⁅h, v⁆ = 0 := by
    intro h hh
    have hbr_orth : ⁅h, v⁆ ∈ orthComp I H := by
      intro y hy
      rw [B_ad_skew I h y v]
      have hhy : ⁅h, y⁆ ∈ H := H.lie_mem hh hy
      rw [hv_orth ⁅h, y⁆ hhy, neg_zero]
    rw [horth_eq, Submodule.mem_span_singleton] at hbr_orth
    obtain ⟨c, hc⟩ := hbr_orth
    have h0 : I.B ⁅h, v⁆ v = 0 := B_bracket_self_eq_zero I h v
    rw [← hc, map_smul, LinearMap.smul_apply, smul_eq_mul] at h0
    have hvpos : 0 < I.B v v := I.pos_def v hv_ne
    have hc0 : c = 0 := by
      rcases mul_eq_zero.mp h0 with hc0 | hv0
      · exact hc0
      · linarith
    rw [← hc, hc0, zero_smul]
  have hbr_all_v : ∀ x : L, ⁅x, v⁆ = 0 := by
    intro x
    have hx : x = (x - φ x • v) + φ x • v := by abel
    rw [hx, add_lie, smul_lie, lie_self, smul_zero, add_zero]
    exact hbr_H_v (x - φ x • v) (hdecomp x)
  have hcenter : ∀ w ∈ orthComp I H, w ∈ LieAlgebra.center ℝ L := by
    intro w hw
    rw [horth_eq, Submodule.mem_span_singleton] at hw
    obtain ⟨c, rfl⟩ := hw
    intro x
    rw [lie_smul, hbr_all_v x, smul_zero]
  have hideal : ∀ x : L, ∀ h ∈ H, ⁅x, h⁆ ∈ H := by
    intro x h hh
    have hx : x = (x - φ x • v) + φ x • v := by abel
    rw [hx, add_lie, smul_lie]
    have hvh : ⁅v, h⁆ = 0 := by
      rw [← lie_skew, hbr_H_v h hh, neg_zero]
    rw [hvh, smul_zero, add_zero]
    exact H.lie_mem (hdecomp x) hh
  have hderived : ∀ x y : L, ⁅x, y⁆ ∈ H := by
    intro x y
    have hy : y = (y - φ y • v) + φ y • v := by abel
    rw [hy, lie_add, lie_smul, hbr_all_v x, smul_zero, add_zero]
    exact hideal x (y - φ y • v) (hdecomp y)
  exact ⟨hcompl, ⟨v, hv_orth, hv_ne, horth_eq⟩, hcenter, hideal, hderived⟩

/-! ### Section 3: Part 2 — Realizing any central complementary line -/

private lemma part2
    (L : Type) [LieRing L] [LieAlgebra ℝ L] [Module.Finite ℝ L]
    (I : AdInvariantInnerProduct L) (H : LieSubalgebra ℝ L)
    (hcodim : ∃ φ : L →ₗ[ℝ] ℝ, φ ≠ 0 ∧ LinearMap.ker φ = (H : Submodule ℝ L))
    (w : L) (hw_center : w ∈ LieAlgebra.center ℝ L) (hw_notH : w ∉ H) :
    IsCompl (H : Submodule ℝ L) (Submodule.span ℝ {w}) ∧
    ∃ I' : AdInvariantInnerProduct L, orthComp I' H = Submodule.span ℝ {w} := by
  have hderived : ∀ x y : L, ⁅x, y⁆ ∈ H := (part1 L I H hcodim).2.2.2.2
  obtain ⟨φ, _, hker⟩ := hcodim
  have hφw_ne : φ w ≠ 0 := by
    intro h0
    apply hw_notH
    have : w ∈ LinearMap.ker φ := h0
    rw [hker] at this
    exact this
  let ψ : L →ₗ[ℝ] ℝ := (φ w)⁻¹ • φ
  have hψw : ψ w = 1 := by
    simp [ψ, inv_mul_cancel₀ hφw_ne]
  have hψ_ker : ∀ x : L, ψ x = 0 ↔ x ∈ H := by
    intro x
    constructor
    · intro hx
      have hφx : φ x = 0 := by
        simp only [ψ, LinearMap.smul_apply, smul_eq_mul] at hx
        rcases mul_eq_zero.mp hx with hinv | h0
        · exact absurd (inv_eq_zero.mp hinv) hφw_ne
        · exact h0
      have : x ∈ LinearMap.ker φ := hφx
      rw [hker] at this
      exact this
    · intro hx
      have hx' : x ∈ (H : Submodule ℝ L) := hx
      rw [← hker, LinearMap.mem_ker] at hx'
      simp [ψ, hx']
  let pH : L →ₗ[ℝ] L := LinearMap.id - ψ.smulRight w
  have hpH_mem : ∀ x : L, pH x ∈ H := by
    intro x
    rw [← hψ_ker]
    simp [pH, hψw]
  have hpH_of_mem : ∀ h ∈ H, pH h = h := by
    intro h hh
    have hψh : ψ h = 0 := (hψ_ker h).mpr hh
    simp [pH, hψh]
  have hpH_w : pH w = 0 := by
    simp [pH, hψw]
  have hcompl : IsCompl (H : Submodule ℝ L) (Submodule.span ℝ {w}) := by
    constructor
    · rw [Submodule.disjoint_def]
      intro x hxH hxW
      rw [Submodule.mem_span_singleton] at hxW
      obtain ⟨c, rfl⟩ := hxW
      have hc0 : c = 0 := by
        have h0 := (hψ_ker (c • w)).mpr hxH
        rw [map_smul, smul_eq_mul, hψw, mul_one] at h0
        exact h0
      rw [hc0, zero_smul]
    · rw [Submodule.codisjoint_iff_exists_add_eq]
      intro x
      refine ⟨pH x, ψ x • w, hpH_mem x, Submodule.mem_span_singleton.mpr ⟨ψ x, rfl⟩, ?_⟩
      simp [pH]
  let B1 : L →ₗ[ℝ] L →ₗ[ℝ] ℝ :=
    { toFun := fun x => (I.B (pH x)).comp pH + ψ x • ψ
      map_add' := fun x y => by
        ext z
        simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply,
          smul_eq_mul, map_add]
        ring
      map_smul' := fun c x => by
        ext z
        simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply,
          smul_eq_mul, map_smul, RingHom.id_apply]
        ring }
  have hB1_apply : ∀ x y : L, B1 x y = I.B (pH x) (pH y) + ψ x * ψ y := by
    intro x y
    simp [B1]
  have hbr_pH : ∀ x y : L, ⁅pH x, pH y⁆ = ⁅x, y⁆ := by
    intro x y
    have hxw : ∀ a : L, ⁅a, w⁆ = 0 := fun a => hw_center a
    have hwx : ∀ a : L, ⁅w, a⁆ = 0 := fun a => by
      rw [← lie_skew, hxw a, neg_zero]
    simp [pH, sub_lie, lie_sub, smul_lie, lie_smul, hxw, hwx]
  let I' : AdInvariantInnerProduct L :=
    { B := B1
      symm := fun x y => by
        rw [hB1_apply, hB1_apply, I.symm (pH x) (pH y), mul_comm]
      pos_def := fun x hx => by
        rw [hB1_apply]
        by_cases hψx : ψ x = 0
        · have hpHx : pH x = x := by simp [pH, hψx]
          rw [hpHx, hψx, mul_zero, add_zero]
          exact I.pos_def x hx
        · have h1 : 0 ≤ I.B (pH x) (pH x) := B_self_nonneg I (pH x)
          have h2 : 0 < ψ x * ψ x := mul_self_pos.mpr hψx
          linarith
      ad_inv := fun x y z => by
        rw [hB1_apply, hB1_apply]
        have hxyH : ⁅x, y⁆ ∈ H := hderived x y
        have hxzH : ⁅x, z⁆ ∈ H := hderived x z
        rw [hpH_of_mem ⁅x, y⁆ hxyH, hpH_of_mem ⁅x, z⁆ hxzH,
          (hψ_ker ⁅x, y⁆).mpr hxyH, (hψ_ker ⁅x, z⁆).mpr hxzH,
          zero_mul, mul_zero, add_zero, add_zero,
          ← hbr_pH x y, ← hbr_pH x z]
        exact I.ad_inv (pH x) (pH y) (pH z) }
  have horth_eq : orthComp I' H = Submodule.span ℝ {w} := by
    apply le_antisymm
    · intro v hv
      have h0 : I'.B (pH v) v = 0 := hv (pH v) (hpH_mem v)
      change B1 (pH v) v = 0 at h0
      rw [hB1_apply, hpH_of_mem (pH v) (hpH_mem v), (hψ_ker (pH v)).mpr (hpH_mem v),
        zero_mul, add_zero] at h0
      have hpHv0 : pH v = 0 := (B_self_eq_zero_iff I (pH v)).mp h0
      have hv_eq : v = ψ v • w := by
        have hsub : v - ψ v • w = 0 := hpHv0
        exact sub_eq_zero.mp hsub
      rw [hv_eq, Submodule.mem_span_singleton]
      exact ⟨ψ v, rfl⟩
    · rw [Submodule.span_singleton_le_iff_mem]
      intro h hh
      change B1 h w = 0
      rw [hB1_apply, hpH_w, map_zero, (hψ_ker h).mpr hh, zero_mul, add_zero]
  exact ⟨hcompl, I', horth_eq⟩

/-! ### Section 4: Part 3 — Primitive minimal-winding generator in the central torus -/

private lemma vecGcd_eq_zero_iff :
    ∀ {m : ℕ} (v : Fin m → ℤ), vecGcd v = 0 ↔ v = 0 := by
  intro m
  induction m with
  | zero =>
    intro v
    constructor
    · intro _
      funext i
      exact Fin.elim0 i
    · intro _
      rfl
  | succ m ih =>
    intro v
    simp only [vecGcd, Nat.gcd_eq_zero_iff, Int.natAbs_eq_zero]
    rw [ih (fun i => v i.succ)]
    constructor
    · rintro ⟨h0, htail⟩
      funext i
      refine Fin.cases h0 ?_ i
      intro j
      exact congrFun htail j
    · intro hv
      refine ⟨congrFun hv 0, ?_⟩
      funext j
      exact congrFun hv j.succ

private lemma vecGcd_dvd_coord :
    ∀ {m : ℕ} (v : Fin m → ℤ) (i : Fin m), (vecGcd v : ℤ) ∣ v i := by
  intro m
  induction m with
  | zero =>
    intro v i
    exact Fin.elim0 i
  | succ m ih =>
    intro v i
    refine Fin.cases ?_ ?_ i
    · have h1 : vecGcd v ∣ (v 0).natAbs := Nat.gcd_dvd_left _ _
      have h2 : (vecGcd v : ℤ) ∣ ((v 0).natAbs : ℤ) := Int.ofNat_dvd.mpr h1
      exact Int.dvd_trans h2 (Int.natAbs_dvd_self)
    · intro j
      have h1 : vecGcd v ∣ vecGcd (fun k => v k.succ) := Nat.gcd_dvd_right _ _
      have h2 : (vecGcd v : ℤ) ∣ (vecGcd (fun k => v k.succ) : ℤ) := Int.ofNat_dvd.mpr h1
      exact Int.dvd_trans h2 (ih (fun k => v k.succ) j)

private lemma vecGcd_dvd_dot {m : ℕ} (α u : Fin m → ℤ) :
    (vecGcd α : ℤ) ∣ ∑ i : Fin m, α i * u i := by
  apply Finset.dvd_sum
  intro i _
  exact dvd_mul_of_dvd_left (vecGcd_dvd_coord α i) (u i)

private lemma exists_bezout_vec :
    ∀ (m : ℕ) (α : Fin m → ℤ), ∃ w : Fin m → ℤ, ∑ i : Fin m, α i * w i = (vecGcd α : ℤ) := by
  intro m
  induction m with
  | zero =>
    intro α
    refine ⟨0, ?_⟩
    simp [vecGcd]
  | succ m ih =>
    intro α
    set α' : Fin m → ℤ := fun i => α i.succ
    obtain ⟨w', hw'⟩ := ih α'
    set a : ℕ := (α 0).natAbs
    set d' : ℕ := vecGcd α'
    set s : ℤ := if 0 ≤ α 0 then 1 else -1
    have hαs : α 0 * s = (a : ℤ) := by
      dsimp [a, s]
      split_ifs with h0
      · rw [mul_one, Int.natAbs_of_nonneg h0]
      · push Not at h0
        have hna : ((α 0).natAbs : ℤ) = -α 0 := by
          omega
        linarith
    set x : ℤ := Nat.gcdA a d'
    set y : ℤ := Nat.gcdB a d'
    have hbez : (Nat.gcd a d' : ℤ) = (a : ℤ) * x + (d' : ℤ) * y :=
      Nat.gcd_eq_gcd_ab a d'
    refine ⟨Fin.cons (s * x) (fun i => y * w' i), ?_⟩
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    have htail : ∑ i : Fin m, α i.succ * (y * w' i) = y * ∑ i : Fin m, α' i * w' i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      dsimp [α']
      ring
    rw [htail, hw']
    have hhead : α 0 * (s * x) = (a : ℤ) * x := by
      rw [← mul_assoc, hαs]
    rw [hhead]
    dsimp [vecGcd, a, d'] at hbez ⊢
    linarith

private lemma primitive_of_bezout {m : ℕ} (α w : Fin m → ℤ)
    (hα : α ≠ 0) (hw : ∑ i : Fin m, α i * w i = (vecGcd α : ℤ)) :
    vecGcd w = 1 := by
  have hd_pos : 0 < vecGcd α :=
    Nat.pos_of_ne_zero (fun h => hα ((vecGcd_eq_zero_iff α).mp h))
  have hw_ne : w ≠ 0 := by
    intro hw0
    subst hw0
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero] at hw
    have : vecGcd α = 0 := Int.ofNat.inj hw.symm
    omega
  have hg_pos : 0 < vecGcd w :=
    Nat.pos_of_ne_zero (fun h => hw_ne ((vecGcd_eq_zero_iff w).mp h))
  have hdvd_sum : ((vecGcd α * vecGcd w : ℕ) : ℤ) ∣ ∑ i : Fin m, α i * w i := by
    rw [Nat.cast_mul]
    apply Finset.dvd_sum
    intro i _
    exact mul_dvd_mul (vecGcd_dvd_coord α i) (vecGcd_dvd_coord w i)
  rw [hw] at hdvd_sum
  have hdvd_nat : vecGcd α * vecGcd w ∣ vecGcd α := Int.ofNat_dvd.mp hdvd_sum
  have hle : vecGcd α * vecGcd w ≤ vecGcd α := Nat.le_of_dvd hd_pos hdvd_nat
  have hg_le : vecGcd w ≤ 1 := by
    nlinarith
  omega

private lemma part3 (m : ℕ) (α : Fin m → ℤ) (hα : α ≠ 0) :
    0 < vecGcd α ∧
    (∀ u : Fin m → ℤ, (vecGcd α : ℤ) ∣ ∑ i : Fin m, α i * u i) ∧
    (∃ w : Fin m → ℤ, (∑ i : Fin m, α i * w i = (vecGcd α : ℤ)) ∧ vecGcd w = 1) ∧
    (vecGcd α = 1 → ∀ w : Fin m → ℤ, (∑ i : Fin m, α i * w i = 1) →
      ∀ t : ℝ, (∑ i : Fin m, (α i : ℝ) * (t * (w i : ℝ))) ∈ Set.range (Int.cast : ℤ → ℝ) →
      t ∈ Set.range (Int.cast : ℤ → ℝ)) := by
  have hd_pos : 0 < vecGcd α :=
    Nat.pos_of_ne_zero (fun h => hα ((vecGcd_eq_zero_iff α).mp h))
  obtain ⟨w, hw⟩ := exists_bezout_vec m α
  have hprim : vecGcd w = 1 := primitive_of_bezout α w hα hw
  refine ⟨hd_pos, vecGcd_dvd_dot α, ⟨w, hw, hprim⟩, ?_⟩
  intro _ w₁ hw₁ t ht
  have hsum : ∑ i : Fin m, (α i : ℝ) * (t * (w₁ i : ℝ)) = t := by
    have h1 : ∀ i : Fin m, (α i : ℝ) * (t * (w₁ i : ℝ)) = t * ((α i * w₁ i : ℤ) : ℝ) := by
      intro i
      push_cast
      ring
    simp_rw [h1, ← Finset.mul_sum]
    have h2 : ∑ i : Fin m, ((α i * w₁ i : ℤ) : ℝ) = ((∑ i : Fin m, α i * w₁ i : ℤ) : ℝ) := by
      push_cast
      rfl
    rw [h2, hw₁, Int.cast_one, mul_one]
  rwa [hsum] at ht

/-! ### Section 5: Part 4 — Combined theorem on `CompactLieProduct S m` -/

private lemma part4
    (S : Type) [LieRing S] [LieAlgebra ℝ S]
    (IS : AdInvariantInnerProduct S) (m : ℕ) (α : Fin m → ℤ) (hα : α ≠ 0) :
    ∃ (w : Fin m → ℤ) (I : AdInvariantInnerProduct (CompactLieProduct S m)),
      vecGcd w = 1 ∧
      (∑ i : Fin m, α i * w i = (vecGcd α : ℤ)) ∧
      orthComp I (centralHyperplane S α) =
        Submodule.span ℝ {CompactLieProduct.mk (0 : S) (fun i => (w i : ℝ))} := by
  have hp3 := part3 m α hα
  have hd_pos : 0 < vecGcd α := hp3.1
  obtain ⟨w, hw_sum, hw_prim⟩ := hp3.2.2.1
  set dR : ℝ := (vecGcd α : ℝ)
  have hdR_pos : 0 < dR := by
    dsimp [dR]
    exact_mod_cast hd_pos
  have hdR_ne : dR ≠ 0 := ne_of_gt hdR_pos
  set wR : Fin m → ℝ := fun i => (w i : ℝ)
  have hdot_wR : ∑ i : Fin m, (α i : ℝ) * wR i = dR := by
    have h1 : ∑ i : Fin m, (α i : ℝ) * wR i = ((∑ i : Fin m, α i * w i : ℤ) : ℝ) := by
      dsimp [wR]
      push_cast
      rfl
    rw [h1, hw_sum]
    dsimp [dR]
    norm_cast
  let φ : (Fin m → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun v => (∑ i : Fin m, (α i : ℝ) * v i) / dR
      map_add' := fun u v => by
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, add_div]
      map_smul' := fun c v => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        have h1 : ∀ i : Fin m, (α i : ℝ) * (c * v i) = c * ((α i : ℝ) * v i) :=
          fun i => by ring
        simp_rw [h1, ← Finset.mul_sum, mul_div_assoc] }
  have hφ_wR : φ wR = 1 := by
    change (∑ i : Fin m, (α i : ℝ) * wR i) / dR = 1
    rw [hdot_wR, div_self hdR_ne]
  have hφ_eq_zero : ∀ v : Fin m → ℝ, φ v = 0 ↔ ∑ i : Fin m, (α i : ℝ) * v i = 0 := by
    intro v
    change (∑ i : Fin m, (α i : ℝ) * v i) / dR = 0 ↔ _
    rw [div_eq_zero_iff]
    exact ⟨fun h => h.resolve_right hdR_ne, fun h => Or.inl h⟩
  let pH : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ) := LinearMap.id - φ.smulRight wR
  have hpH_apply : ∀ v : Fin m → ℝ, ∀ i : Fin m, pH v i = v i - φ v * wR i := by
    intro v i
    simp [pH]
  have hpH_wR : pH wR = 0 := by
    funext i
    rw [hpH_apply, hφ_wR, one_mul, sub_self]
    rfl
  have hφ_pH : ∀ v : Fin m → ℝ, φ (pH v) = 0 := by
    intro v
    simp [pH, hφ_wR]
  let Bprod : CompactLieProduct S m →ₗ[ℝ] CompactLieProduct S m →ₗ[ℝ] ℝ :=
    { toFun := fun x =>
        { toFun := fun y =>
            IS.B x.semisimple y.semisimple +
              (∑ i : Fin m, pH x.central i * pH y.central i) +
              φ x.central * φ y.central
          map_add' := fun y z => by
            change IS.B x.semisimple (y.semisimple + z.semisimple) +
                (∑ i : Fin m, pH x.central i * pH (y.central + z.central) i) +
                φ x.central * φ (y.central + z.central) = _
            rw [map_add, map_add, map_add]
            simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
            ring
          map_smul' := fun c y => by
            change IS.B x.semisimple (c • y.semisimple) +
                (∑ i : Fin m, pH x.central i * pH (c • y.central) i) +
                φ x.central * φ (c • y.central) = _
            rw [map_smul, map_smul, map_smul]
            simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
            have h1 : ∀ i : Fin m, pH x.central i * (c * pH y.central i) =
                c * (pH x.central i * pH y.central i) := fun i => by ring
            simp_rw [h1, ← Finset.mul_sum]
            ring }
      map_add' := fun x y => by
        ext z
        simp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk]
        change IS.B (x.semisimple + y.semisimple) z.semisimple +
            (∑ i : Fin m, pH (x.central + y.central) i * pH z.central i) +
            φ (x.central + y.central) * φ z.central = _
        rw [map_add, LinearMap.add_apply, map_add, map_add]
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
        ring
      map_smul' := fun c x => by
        ext z
        simp only [LinearMap.smul_apply, smul_eq_mul, LinearMap.coe_mk, AddHom.coe_mk,
          RingHom.id_apply]
        change IS.B (c • x.semisimple) z.semisimple +
            (∑ i : Fin m, pH (c • x.central) i * pH z.central i) +
            φ (c • x.central) * φ z.central = _
        rw [map_smul, LinearMap.smul_apply, map_smul, map_smul]
        simp only [Pi.smul_apply, smul_eq_mul]
        have h1 : ∀ i : Fin m, c * pH x.central i * pH z.central i =
            c * (pH x.central i * pH z.central i) := fun i => by ring
        simp_rw [h1, ← Finset.mul_sum]
        ring }
  have hsum_sq_nonneg : ∀ v : Fin m → ℝ, 0 ≤ ∑ i : Fin m, v i * v i := by
    intro v
    apply Finset.sum_nonneg
    intro i _
    exact mul_self_nonneg (v i)
  have hsum_sq_eq_zero : ∀ v : Fin m → ℝ, (∑ i : Fin m, v i * v i = 0) → v = 0 := by
    intro v hv
    have hall : ∀ i ∈ (Finset.univ : Finset (Fin m)), v i * v i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_self_nonneg (v i))).mp hv
    funext i
    exact mul_self_eq_zero.mp (hall i (Finset.mem_univ i))
  let I : AdInvariantInnerProduct (CompactLieProduct S m) :=
    { B := Bprod
      symm := fun x y => by
        change IS.B x.semisimple y.semisimple +
            (∑ i : Fin m, pH x.central i * pH y.central i) +
            φ x.central * φ y.central =
          IS.B y.semisimple x.semisimple +
            (∑ i : Fin m, pH y.central i * pH x.central i) +
            φ y.central * φ x.central
        rw [IS.symm x.semisimple y.semisimple, mul_comm (φ x.central) (φ y.central)]
        have h1 : ∀ i : Fin m, pH x.central i * pH y.central i =
            pH y.central i * pH x.central i := fun i => mul_comm _ _
        simp_rw [h1]
      pos_def := fun x hx => by
        change 0 < IS.B x.semisimple x.semisimple +
            (∑ i : Fin m, pH x.central i * pH x.central i) +
            φ x.central * φ x.central
        have h1 : 0 ≤ IS.B x.semisimple x.semisimple := B_self_nonneg IS x.semisimple
        have h2 : 0 ≤ ∑ i : Fin m, pH x.central i * pH x.central i := hsum_sq_nonneg (pH x.central)
        have h3 : 0 ≤ φ x.central * φ x.central := mul_self_nonneg (φ x.central)
        by_cases hs : x.semisimple ≠ 0
        · have hspos := IS.pos_def x.semisimple hs
          linarith
        · push Not at hs
          by_cases hφx : φ x.central ≠ 0
          · have hφpos : 0 < φ x.central * φ x.central := mul_self_pos.mpr hφx
            linarith
          · push Not at hφx
            have hc_ne : x.central ≠ 0 := by
              intro hc0
              apply hx
              cases x
              simp only at hs hc0
              subst hs hc0
              rfl
            have hpHx : pH x.central = x.central := by
              funext i
              rw [hpH_apply, hφx, zero_mul, sub_zero]
            have h2ne : ∑ i : Fin m, pH x.central i * pH x.central i ≠ 0 := by
              intro h0
              have := hsum_sq_eq_zero (pH x.central) h0
              rw [hpHx] at this
              exact hc_ne this
            have h2pos : 0 < ∑ i : Fin m, pH x.central i * pH x.central i :=
              lt_of_le_of_ne h2 (Ne.symm h2ne)
            linarith
      ad_inv := fun x y z => by
        change (IS.B ⁅x.semisimple, y.semisimple⁆ z.semisimple +
            (∑ i : Fin m, pH 0 i * pH z.central i) +
            φ 0 * φ z.central) +
          (IS.B y.semisimple ⁅x.semisimple, z.semisimple⁆ +
            (∑ i : Fin m, pH y.central i * pH 0 i) +
            φ y.central * φ 0) = 0
        simp only [map_zero, Pi.zero_apply, zero_mul, mul_zero, Finset.sum_const_zero, add_zero]
        exact IS.ad_inv x.semisimple y.semisimple z.semisimple }
  refine ⟨w, I, hw_prim, hw_sum, ?_⟩
  apply le_antisymm
  · intro v hv
    let x : CompactLieProduct S m := ⟨v.semisimple, pH v.central⟩
    have hxH : x ∈ centralHyperplane S α := by
      show ∑ i : Fin m, (α i : ℝ) * pH v.central i = 0
      exact (hφ_eq_zero (pH v.central)).mp (hφ_pH v.central)
    have h0 : I.B x v = 0 := hv x hxH
    change IS.B v.semisimple v.semisimple +
        (∑ i : Fin m, pH (pH v.central) i * pH v.central i) +
        φ (pH v.central) * φ v.central = 0 at h0
    have hpHpH : pH (pH v.central) = pH v.central := by
      funext i
      rw [hpH_apply, hφ_pH v.central, zero_mul, sub_zero]
    rw [hpHpH, hφ_pH v.central, zero_mul, add_zero] at h0
    have h1 : 0 ≤ IS.B v.semisimple v.semisimple := B_self_nonneg IS v.semisimple
    have h2 : 0 ≤ ∑ i : Fin m, pH v.central i * pH v.central i := hsum_sq_nonneg (pH v.central)
    have h1eq : IS.B v.semisimple v.semisimple = 0 := by linarith
    have h2eq : ∑ i : Fin m, pH v.central i * pH v.central i = 0 := by linarith
    have hs0 : v.semisimple = 0 := (B_self_eq_zero_iff IS v.semisimple).mp h1eq
    have hpH0 : pH v.central = 0 := hsum_sq_eq_zero (pH v.central) h2eq
    have hceq : v.central = φ v.central • wR := by
      funext i
      have hi : pH v.central i = 0 := congrFun hpH0 i
      rw [hpH_apply] at hi
      simp only [Pi.smul_apply, smul_eq_mul]
      linarith
    rw [Submodule.mem_span_singleton]
    refine ⟨φ v.central, ?_⟩
    cases v
    simp only at hs0 hceq ⊢
    change CompactLieProduct.mk (φ _ • (0 : S)) (φ _ • wR) = _
    rw [smul_zero, ← hs0, ← hceq]
  · rw [Submodule.span_singleton_le_iff_mem]
    intro x hx
    change IS.B x.semisimple 0 +
        (∑ i : Fin m, pH x.central i * pH wR i) +
        φ x.central * φ wR = 0
    have hφx : φ x.central = 0 := (hφ_eq_zero x.central).mpr hx
    rw [map_zero, hpH_wR, hφx, zero_mul]
    simp

end OMA.P_mo_356846

theorem OMA.solution : type_of% @OMA.S_mo_356846.main :=
  ⟨OMA.P_mo_356846.part1,
   OMA.P_mo_356846.part2,
   OMA.P_mo_356846.part3,
   OMA.P_mo_356846.part4⟩
