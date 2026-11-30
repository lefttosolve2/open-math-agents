import OMAStatements.S_mo_198061

namespace OMA.P_mo_198061

private abbrev V := Fin 3 → ℂ
private abbrev F2 := FreeGroup (Fin 2)

private def comm {G : Type*} [Group G] (x y : G) : G := x * y * x⁻¹ * y⁻¹

private lemma map_comm {G H : Type*} [Group G] [Group H] (φ : G →* H) (x y : G) :
    φ (comm x y) = comm (φ x) (φ y) := by
  simp [comm]

private lemma not_solvable3_F2 :
    ¬ ∀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ : F2,
      comm (comm (comm a₁ a₂) (comm a₃ a₄)) (comm (comm a₅ a₆) (comm a₇ a₈)) = 1 := by
  intro h
  let p : Equiv.Perm (Fin 5) := ⟨![1, 2, 0, 3, 4], ![2, 0, 1, 3, 4], by decide, by decide⟩
  let q : Equiv.Perm (Fin 5) := ⟨![0, 1, 3, 4, 2], ![0, 1, 4, 2, 3], by decide, by decide⟩
  let c1 : Equiv.Perm (Fin 5) := ⟨![3, 1, 0, 2, 4], ![2, 1, 3, 0, 4], by decide, by decide⟩
  let c2 : Equiv.Perm (Fin 5) := ⟨![4, 1, 0, 3, 2], ![2, 1, 4, 3, 0], by decide, by decide⟩
  let c3 : Equiv.Perm (Fin 5) := ⟨![0, 3, 1, 2, 4], ![0, 2, 3, 1, 4], by decide, by decide⟩
  let d1 : Equiv.Perm (Fin 5) := ⟨![2, 1, 0, 4, 3], ![2, 1, 0, 4, 3], by decide, by decide⟩
  let d2 : Equiv.Perm (Fin 5) := ⟨![1, 0, 3, 2, 4], ![1, 0, 3, 2, 4], by decide, by decide⟩
  have hc1 : comm p q = c1 := by ext i; fin_cases i <;> decide
  have hc2 : comm p q⁻¹ = c2 := by ext i; fin_cases i <;> decide
  have hc3 : comm p⁻¹ q = c3 := by ext i; fin_cases i <;> decide
  have hd1 : comm c1 c2 = d1 := by ext i; fin_cases i <;> decide
  have hd2 : comm c1 c3 = d2 := by ext i; fin_cases i <;> decide
  let ψ : F2 →* Equiv.Perm (Fin 5) := FreeGroup.lift ![p, q]
  let x : F2 := FreeGroup.of 0
  let y : F2 := FreeGroup.of 1
  have h0 := congrArg ψ (h x y x y⁻¹ x y x⁻¹ y)
  simp only [map_comm, map_one, map_inv] at h0
  have hx : ψ x = p := by simp [ψ, x]
  have hy : ψ y = q := by simp [ψ, y]
  rw [hx, hy, hc1, hc2, hc3, hd1, hd2] at h0
  have hne : (comm d1 d2) 0 ≠ (1 : Equiv.Perm (Fin 5)) 0 := by decide
  exact hne (congrArg (fun σ : Equiv.Perm (Fin 5) => σ 0) h0)

private noncomputable def toEnd : Matrix.SpecialLinearGroup (Fin 3) ℤ →* Module.End ℂ V where
  toFun M := Matrix.toLin' (M.1.map (Int.cast : ℤ → ℂ))
  map_one' := by
    have h1 : ((1 : Matrix.SpecialLinearGroup (Fin 3) ℤ).1.map (Int.cast : ℤ → ℂ)) = 1 := by
      ext i j; simp [Matrix.one_apply]
    rw [h1]; exact Matrix.toLin'_one
  map_mul' M N := by
    have hm : ((M * N).1.map (Int.cast : ℤ → ℂ)) =
        M.1.map (Int.cast : ℤ → ℂ) * N.1.map (Int.cast : ℤ → ℂ) := by
      ext i j; simp [Matrix.mul_apply, Int.cast_sum, Int.cast_mul]
    rw [hm]; exact Matrix.toLin'_mul _ _

private lemma toEnd_injective : Function.Injective toEnd := by
  intro M N h
  have hmat : M.1.map (Int.cast : ℤ → ℂ) = N.1.map (Int.cast : ℤ → ℂ) :=
    Matrix.toLin'.injective h
  apply Subtype.ext
  ext i j
  exact Int.cast_injective (congrFun (congrFun hmat i) j)

private lemma end_scalar_of_finrank_one {W : Type*} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] (hdim : Module.finrank ℂ W = 1) (T : Module.End ℂ W) :
    ∃ c : ℂ, T = c • (1 : Module.End ℂ W) := by
  haveI : Nontrivial W := Module.nontrivial_of_finrank_eq_succ hdim
  obtain ⟨c, hc⟩ := T.exists_eigenvalue
  refine ⟨c, ?_⟩
  have hker_ne : T.eigenspace c ≠ ⊥ := hc
  have hpos : 0 < Module.finrank ℂ (T.eigenspace c) :=
    Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hker_ne)
  have hle : Module.finrank ℂ (T.eigenspace c) ≤ Module.finrank ℂ W :=
    Submodule.finrank_le _
  have heq_dim : Module.finrank ℂ (T.eigenspace c) = Module.finrank ℂ W := by
    omega
  have htop : T.eigenspace c = ⊤ :=
    Submodule.eq_top_of_finrank_eq heq_dim
  apply LinearMap.ext; intro w
  have hw : w ∈ T.eigenspace c := by rw [htop]; trivial
  exact Module.End.mem_eigenspace_iff.mp hw

private lemma schur_lemma {W : Type*} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] [Nontrivial W]
    (ρ : F2 →* Module.End ℂ W)
    (hirr : ∀ S : Submodule ℂ W, (∀ g, S.map (ρ g) ≤ S) → S = ⊥ ∨ S = ⊤)
    (T : Module.End ℂ W) (hcomm : ∀ g, T * ρ g = ρ g * T) :
    ∃ c : ℂ, T = c • (1 : Module.End ℂ W) := by
  obtain ⟨c, hc⟩ := T.exists_eigenvalue
  refine ⟨c, ?_⟩
  let E : Submodule ℂ W := T.eigenspace c
  have hE_ne : E ≠ ⊥ := hc
  have hE_inv : ∀ g, E.map (ρ g) ≤ E := by
    intro g
    rintro _ ⟨w, hw, rfl⟩
    have hTw : T w = c • w := Module.End.mem_eigenspace_iff.mp hw
    apply Module.End.mem_eigenspace_iff.mpr
    have h1 : T (ρ g w) = ρ g (T w) := by
      have := congrArg (fun f : Module.End ℂ W => f w) (hcomm g)
      simpa [Module.End.mul_apply] using this
    rw [h1, hTw, map_smul]
  have hE_top : E = ⊤ := (hirr E hE_inv).resolve_left hE_ne
  apply LinearMap.ext; intro w
  have hw : w ∈ E := by rw [hE_top]; trivial
  exact Module.End.mem_eigenspace_iff.mp hw

private lemma comm_acts_id_on_sub {φ : F2 →* Module.End ℂ V} {S : Submodule ℂ V}
    (hS : ∀ g, ∃ c : ℂ, ∀ v ∈ S, φ g v = c • v) (g₁ g₂ : F2) :
    ∀ v ∈ S, φ (comm g₁ g₂) v = v := by
  intro v hv
  obtain ⟨c₁, hc₁⟩ := hS g₁
  obtain ⟨c₂, hc₂⟩ := hS g₂
  obtain ⟨d₁, hd₁⟩ := hS g₁⁻¹
  obtain ⟨d₂, hd₂⟩ := hS g₂⁻¹
  have hmem : ∀ g, ∀ u ∈ S, φ g u ∈ S := by
    intro g u hu
    obtain ⟨c, hc⟩ := hS g
    rw [hc u hu]; exact S.smul_mem c hu
  have h1 : φ (g₁ * g₁⁻¹) v = v := by simp
  have h1' : (c₁ * d₁) • v = v := by
    rw [mul_smul, ← hd₁ v hv, ← hc₁ _ (hmem _ v hv)]
    simpa [map_mul, Module.End.mul_apply] using h1
  have h2 : φ (g₂ * g₂⁻¹) v = v := by simp
  have h2' : (c₂ * d₂) • v = v := by
    rw [mul_smul, ← hd₂ v hv, ← hc₂ _ (hmem _ v hv)]
    simpa [map_mul, Module.End.mul_apply] using h2
  have hcomm_eval : φ (comm g₁ g₂) v = (c₁ * c₂ * d₁ * d₂) • v := by
    simp only [comm, map_mul, Module.End.mul_apply]
    rw [hd₂ v hv, map_smul, map_smul, map_smul,
        hd₁ v hv, map_smul, map_smul,
        hc₂ v hv, map_smul,
        hc₁ v hv, smul_smul, smul_smul, smul_smul]
    congr 1; ring
  rw [hcomm_eval]
  have hr : c₁ * c₂ * d₁ * d₂ = (c₁ * d₁) * (c₂ * d₂) := by ring
  rw [hr, mul_smul, h2', h1']

private lemma comm_acts_id_on_quot {φ : F2 →* Module.End ℂ V} {S W : Submodule ℂ V}
    (hSW : S ≤ W)
    (hinvS : ∀ g, S.map (φ g) ≤ S)
    (hinvW : ∀ g, W.map (φ g) ≤ W)
    (hQ : ∀ g, ∃ c : ℂ, ∀ v ∈ W, φ g v - c • v ∈ S) (g₁ g₂ : F2) :
    ∀ v ∈ W, φ (comm g₁ g₂) v - v ∈ S := by
  intro v hv
  obtain ⟨c₁, hc₁⟩ := hQ g₁
  obtain ⟨c₂, hc₂⟩ := hQ g₂
  obtain ⟨d₁, hd₁⟩ := hQ g₁⁻¹
  obtain ⟨d₂, hd₂⟩ := hQ g₂⁻¹
  have hmS : ∀ g, ∀ u ∈ S, φ g u ∈ S := fun g u hu => hinvS g ⟨u, hu, rfl⟩
  have hmW : ∀ g, ∀ u ∈ W, φ g u ∈ W := fun g u hu => hinvW g ⟨u, hu, rfl⟩
  have hstep : ∀ g h : F2, ∀ a b : ℂ,
      (∀ u ∈ W, φ g u - a • u ∈ S) → (∀ u ∈ W, φ h u - b • u ∈ S) →
      ∀ u ∈ W, φ (g * h) u - (a * b) • u ∈ S := by
    intro g h a b hg hh u hu
    have h1 : φ g (φ h u - b • u) ∈ S := hmS g _ (hh u hu)
    have h2 : b • (φ g u - a • u) ∈ S := S.smul_mem b (hg u hu)
    have hsum := S.add_mem h1 h2
    have heq : φ g (φ h u - b • u) + b • (φ g u - a • u) = φ (g * h) u - (a * b) • u := by
      simp only [map_sub, map_smul, map_mul, Module.End.mul_apply, smul_sub, smul_smul]
      rw [mul_comm b a]; abel
    rwa [heq] at hsum
  have h12 := hstep g₁ g₂ c₁ c₂ hc₁ hc₂
  have h34 := hstep g₁⁻¹ g₂⁻¹ d₁ d₂ hd₁ hd₂
  have hall := hstep (g₁ * g₂) (g₁⁻¹ * g₂⁻¹) (c₁ * c₂) (d₁ * d₂) h12 h34 v hv
  have hg1 := hstep g₁ g₁⁻¹ c₁ d₁ hc₁ hd₁ v hv
  have hg2 := hstep g₂ g₂⁻¹ c₂ d₂ hc₂ hd₂ v hv
  simp only [mul_inv_cancel, map_one, Module.End.one_apply] at hg1 hg2
  have hcomb : (c₂ * d₂) • (v - (c₁ * d₁) • v) + (v - (c₂ * d₂) • v) ∈ S :=
    S.add_mem (S.smul_mem _ hg1) hg2
  have hcomb_eq : (c₂ * d₂) • (v - (c₁ * d₁) • v) + (v - (c₂ * d₂) • v) =
      v - ((c₁ * c₂) * (d₁ * d₂)) • v := by
    rw [smul_sub, smul_smul]
    have hr : c₂ * d₂ * (c₁ * d₁) = c₁ * c₂ * (d₁ * d₂) := by ring
    rw [hr]; abel
  rw [hcomb_eq] at hcomb
  have hfin := S.sub_mem hall hcomb
  have hfin_eq : φ (g₁ * g₂ * (g₁⁻¹ * g₂⁻¹)) v - ((c₁ * c₂) * (d₁ * d₂)) • v -
      (v - ((c₁ * c₂) * (d₁ * d₂)) • v) = φ (comm g₁ g₂) v - v := by
    simp only [comm, mul_assoc]; abel
  rwa [hfin_eq] at hfin

private lemma comm_eq_one_of_two_step {φ : F2 →* Module.End ℂ V} {S : Submodule ℂ V}
    {h₁ h₂ : F2}
    (h1S : ∀ v ∈ S, φ h₁ v = v) (h1V : ∀ v : V, φ h₁ v - v ∈ S)
    (h2S : ∀ v ∈ S, φ h₂ v = v) (h2V : ∀ v : V, φ h₂ v - v ∈ S) :
    φ (comm h₁ h₂) = 1 := by
  have hcomm_eq : φ (h₁ * h₂) = φ (h₂ * h₁) := by
    apply LinearMap.ext; intro v
    simp only [map_mul, Module.End.mul_apply]
    have hA : φ h₁ (φ h₂ v - v) = φ h₂ v - v := h1S _ (h2V v)
    have hB : φ h₂ (φ h₁ v - v) = φ h₁ v - v := h2S _ (h1V v)
    rw [map_sub] at hA hB
    have hA' : φ h₁ (φ h₂ v) = φ h₁ v + φ h₂ v - v := by
      have := congrArg (fun x => x + φ h₁ v) hA
      have hr : φ h₂ v - v + φ h₁ v = φ h₁ v + φ h₂ v - v := by abel
      simpa [sub_add_cancel, hr] using this
    have hB' : φ h₂ (φ h₁ v) = φ h₁ v + φ h₂ v - v := by
      have := congrArg (fun x => x + φ h₂ v) hB
      have hr : φ h₁ v - v + φ h₂ v = φ h₁ v + φ h₂ v - v := by abel
      simpa [sub_add_cancel, hr] using this
    rw [hA', hB']
  have h1 : φ (h₁ * h₂) * φ (h₁⁻¹ * h₂⁻¹) = 1 := by
    rw [hcomm_eq, ← map_mul]
    have : h₂ * h₁ * (h₁⁻¹ * h₂⁻¹) = 1 := by group
    rw [this, map_one]
  simpa [comm, mul_assoc, map_mul] using h1

private lemma not_two_step_scalar {φ : F2 →* Module.End ℂ V} (hinj : Function.Injective φ)
    (S : Submodule ℂ V) (hinv : ∀ g, S.map (φ g) ≤ S)
    (hS : ∀ g, ∃ c : ℂ, ∀ v ∈ S, φ g v = c • v)
    (hQ : ∀ g, ∃ c : ℂ, ∀ v : V, φ g v - c • v ∈ S) : False := by
  apply not_solvable3_F2
  intro a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈
  have h2 : ∀ b₁ b₂ b₃ b₄ : F2, comm (comm b₁ b₂) (comm b₃ b₄) = 1 := by
    intro b₁ b₂ b₃ b₄
    apply hinj
    rw [map_one]
    exact comm_eq_one_of_two_step
      (comm_acts_id_on_sub hS b₁ b₂)
      (fun v => comm_acts_id_on_quot le_top hinv (fun _ => le_top)
        (fun g => by obtain ⟨c, hc⟩ := hQ g; exact ⟨c, fun u _ => hc u⟩) b₁ b₂ v trivial)
      (comm_acts_id_on_sub hS b₃ b₄)
      (fun v => comm_acts_id_on_quot le_top hinv (fun _ => le_top)
        (fun g => by obtain ⟨c, hc⟩ := hQ g; exact ⟨c, fun u _ => hc u⟩) b₃ b₄ v trivial)
  rw [h2 a₁ a₂ a₃ a₄, h2 a₅ a₆ a₇ a₈]
  simp [comm]

private lemma not_flag_scalar {φ : F2 →* Module.End ℂ V} (hinj : Function.Injective φ)
    (U W : Submodule ℂ V) (hUW : U ≤ W)
    (hinvU : ∀ g, U.map (φ g) ≤ U) (hinvW : ∀ g, W.map (φ g) ≤ W)
    (hU : ∀ g, ∃ c : ℂ, ∀ v ∈ U, φ g v = c • v)
    (hWU : ∀ g, ∃ c : ℂ, ∀ v ∈ W, φ g v - c • v ∈ U)
    (hVW : ∀ g, ∃ c : ℂ, ∀ v : V, φ g v - c • v ∈ W) : False := by
  apply not_solvable3_F2
  intro a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈
  have hdouble : ∀ b₁ b₂ b₃ b₄ : F2,
      (∀ v ∈ U, φ (comm (comm b₁ b₂) (comm b₃ b₄)) v = v) ∧
      (∀ v : V, φ (comm (comm b₁ b₂) (comm b₃ b₄)) v - v ∈ U) := by
    intro b₁ b₂ b₃ b₄
    let c₁ := comm b₁ b₂
    let c₂ := comm b₃ b₄
    have hcU : ∀ c ∈ ({c₁, c₂} : Set F2), ∀ u ∈ U, φ c u = u := by
      rintro c (rfl | rfl)
      · exact comm_acts_id_on_sub hU b₁ b₂
      · exact comm_acts_id_on_sub hU b₃ b₄
    have hcWU : ∀ c ∈ ({c₁, c₂} : Set F2), ∀ w ∈ W, φ c w - w ∈ U := by
      rintro c (rfl | rfl)
      · exact comm_acts_id_on_quot hUW hinvU hinvW hWU b₁ b₂
      · exact comm_acts_id_on_quot hUW hinvU hinvW hWU b₃ b₄
    have hcVW : ∀ c ∈ ({c₁, c₂} : Set F2), ∀ v : V, φ c v - v ∈ W := by
      rintro c (rfl | rfl)
      · exact fun v => comm_acts_id_on_quot le_top hinvW (fun _ => le_top)
          (fun g => by obtain ⟨k, hk⟩ := hVW g; exact ⟨k, fun u _ => hk u⟩) b₁ b₂ v trivial
      · exact fun v => comm_acts_id_on_quot le_top hinvW (fun _ => le_top)
          (fun g => by obtain ⟨k, hk⟩ := hVW g; exact ⟨k, fun u _ => hk u⟩) b₃ b₄ v trivial
    have hdiff_U : ∀ v : V, φ (c₁ * c₂) v - φ (c₂ * c₁) v ∈ U := by
      intro v
      have h1 : φ c₁ (φ c₂ v - v) - (φ c₂ v - v) ∈ U :=
        hcWU c₁ (Or.inl rfl) _ (hcVW c₂ (Or.inr rfl) v)
      have h2 : φ c₂ (φ c₁ v - v) - (φ c₁ v - v) ∈ U :=
        hcWU c₂ (Or.inr rfl) _ (hcVW c₁ (Or.inl rfl) v)
      have hsub := U.sub_mem h1 h2
      have heq : (φ c₁ (φ c₂ v - v) - (φ c₂ v - v)) - (φ c₂ (φ c₁ v - v) - (φ c₁ v - v)) =
          φ (c₁ * c₂) v - φ (c₂ * c₁) v := by
        simp only [map_sub, map_mul, Module.End.mul_apply]; abel
      rwa [heq] at hsub
    have hdiff_W : ∀ w ∈ W, φ (c₁ * c₂) w - φ (c₂ * c₁) w = 0 := by
      intro w hw
      have h1 : φ c₁ (φ c₂ w - w) = φ c₂ w - w :=
        hcU c₁ (Or.inl rfl) _ (hcWU c₂ (Or.inr rfl) w hw)
      have h2 : φ c₂ (φ c₁ w - w) = φ c₁ w - w :=
        hcU c₂ (Or.inr rfl) _ (hcWU c₁ (Or.inl rfl) w hw)
      rw [map_sub] at h1 h2
      have h1' : φ (c₁ * c₂) w = φ c₁ w + φ c₂ w - w := by
        simp only [map_mul, Module.End.mul_apply]
        have := congrArg (fun x => x + φ c₁ w) h1
        have hr : φ c₂ w - w + φ c₁ w = φ c₁ w + φ c₂ w - w := by abel
        simpa [sub_add_cancel, hr] using this
      have h2' : φ (c₂ * c₁) w = φ c₁ w + φ c₂ w - w := by
        simp only [map_mul, Module.End.mul_apply]
        have := congrArg (fun x => x + φ c₂ w) h2
        have hr : φ c₁ w - w + φ c₂ w = φ c₁ w + φ c₂ w - w := by abel
        simpa [sub_add_cancel, hr] using this
      rw [h1', h2', sub_self]
    have hcomm_eq : ∀ v : V,
        φ (comm c₁ c₂) v - v =
        φ (c₁ * c₂) (φ (c₂ * c₁)⁻¹ v) - φ (c₂ * c₁) (φ (c₂ * c₁)⁻¹ v) := by
      intro v
      have hL : φ (comm c₁ c₂) v = φ (c₁ * c₂) (φ (c₂ * c₁)⁻¹ v) := by
        rw [← Module.End.mul_apply, ← map_mul]
        congr 1; simp [comm, mul_assoc]
      have hR : φ (c₂ * c₁) (φ (c₂ * c₁)⁻¹ v) = v := by
        rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
      rw [hL, hR]
    refine ⟨fun u hu => ?_, fun v => ?_⟩
    · have h0 : φ (comm c₁ c₂) u - u = 0 := by
        rw [hcomm_eq u]
        exact hdiff_W _ (hinvW _ ⟨u, hUW hu, rfl⟩)
      exact sub_eq_zero.mp h0
    · rw [hcomm_eq v]
      exact hdiff_U _
  obtain ⟨h1U, h1V⟩ := hdouble a₁ a₂ a₃ a₄
  obtain ⟨h2U, h2V⟩ := hdouble a₅ a₆ a₇ a₈
  apply hinj
  rw [map_one]
  exact comm_eq_one_of_two_step h1U h1V h2U h2V

private lemma scalar_on_finrank_one_sub {S : Submodule ℂ V} (hdim : Module.finrank ℂ S = 1)
    (T : Module.End ℂ V) (hinv : S.map T ≤ S) :
    ∃ c : ℂ, ∀ v ∈ S, T v = c • v := by
  let Ts : Module.End ℂ S := T.restrict (fun v hv => hinv ⟨v, hv, rfl⟩)
  obtain ⟨c, hc⟩ := end_scalar_of_finrank_one hdim Ts
  refine ⟨c, fun v hv => ?_⟩
  have h1 := congrArg (fun f : Module.End ℂ S => (f ⟨v, hv⟩ : V)) hc
  simpa [Ts] using h1

private lemma scalar_on_finrank_one_quot {S W : Submodule ℂ V} (hSW : S ≤ W)
    (hdim : Module.finrank ℂ (W ⧸ S.comap W.subtype) = 1)
    (T : Module.End ℂ V) (hinvS : S.map T ≤ S) (hinvW : W.map T ≤ W) :
    ∃ c : ℂ, ∀ v ∈ W, T v - c • v ∈ S := by
  let Tw : Module.End ℂ W := T.restrict (fun v hv => hinvW ⟨v, hv, rfl⟩)
  let S' : Submodule ℂ W := S.comap W.subtype
  have hS'_inv : S' ≤ S'.comap Tw := by
    intro v hv
    exact hinvS ⟨v.1, hv, rfl⟩
  let Tq : Module.End ℂ (W ⧸ S') := Submodule.mapQ S' S' Tw hS'_inv
  obtain ⟨c, hc⟩ := end_scalar_of_finrank_one hdim Tq
  refine ⟨c, fun v hv => ?_⟩
  have h1 := congrArg (fun f : Module.End ℂ (W ⧸ S') => f (S'.mkQ ⟨v, hv⟩)) hc
  change S'.mkQ (Tw ⟨v, hv⟩) = c • S'.mkQ ⟨v, hv⟩ at h1
  rw [← map_smul, ← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h1
  exact h1

private lemma main_linear (φA φB : F2 →* Module.End ℂ V)
    (hinjA : Function.Injective φA) (hinjB : Function.Injective φB)
    (hcomm : ∀ x y, φA x * φB y = φB y * φA x) : False := by
  classical
  have hVdim : Module.finrank ℂ V = 3 := by simp [V]
  let P : ℕ → Prop := fun n =>
    ∃ U : Submodule ℂ V, (∀ g, U.map (φB g) ≤ U) ∧ U ≠ ⊥ ∧ Module.finrank ℂ U = n
  have hP3 : P 3 := ⟨⊤, fun _ => le_top, top_ne_bot, by rw [finrank_top, hVdim]⟩
  let m := Nat.find (⟨3, hP3⟩ : ∃ n, P n)
  obtain ⟨U, hU_inv, hU_ne, hU_dim⟩ := Nat.find_spec (⟨3, hP3⟩ : ∃ n, P n)
  have hm_le : m ≤ 3 := Nat.find_min' (⟨3, hP3⟩ : ∃ n, P n) hP3
  have hm_pos : 0 < m := by
    dsimp only [m]
    rw [← hU_dim]
    exact Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hU_ne)
  have hU_irr : ∀ S : Submodule ℂ V, S ≤ U → (∀ g, S.map (φB g) ≤ S) → S = ⊥ ∨ S = U := by
    intro S hSU hS_inv
    by_cases hS_bot : S = ⊥
    · exact Or.inl hS_bot
    · right
      have hge : m ≤ Module.finrank ℂ S :=
        Nat.find_min' (⟨3, hP3⟩ : ∃ n, P n) ⟨S, hS_inv, hS_bot, rfl⟩
      have hle : Module.finrank ℂ S ≤ Module.finrank ℂ U := Submodule.finrank_mono hSU
      exact Submodule.eq_of_le_of_finrank_eq hSU (by omega)
  have hcase : m = 1 ∨ m = 2 ∨ m = 3 := by omega
  rcases hcase with hm1 | hm2 | hm3
  · -- Case m = 1: dim U = 1, dim (V / U) = 2
    have hU1 : Module.finrank ℂ U = 1 := by omega
    have hQdim : Module.finrank ℂ (V ⧸ U) = 2 := by
      have h := Submodule.finrank_quotient_add_finrank U
      omega
    let φBQ : F2 →* Module.End ℂ (V ⧸ U) :=
      { toFun := fun g => Submodule.mapQ U U (φB g) (fun v hv => hU_inv g ⟨v, hv, rfl⟩)
        map_one' := by
          apply LinearMap.ext; intro q
          induction q using Submodule.Quotient.induction_on with
          | _ v => simp
        map_mul' := fun g h => by
          apply LinearMap.ext; intro q
          induction q using Submodule.Quotient.induction_on with
          | _ v => simp [Module.End.mul_apply] }
    by_cases hred : ∃ Wbar : Submodule ℂ (V ⧸ U),
        (∀ g, Wbar.map (φBQ g) ≤ Wbar) ∧ Wbar ≠ ⊥ ∧ Wbar ≠ ⊤
    · -- Subcase 1a: V / U has a proper nonzero B-invariant subspace Wbar → full flag for B
      obtain ⟨Wbar, hWb_inv, hWb_ne_bot, hWb_ne_top⟩ := hred
      have hWb_pos : 0 < Module.finrank ℂ Wbar :=
        Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hWb_ne_bot)
      have hWb_lt : Module.finrank ℂ Wbar < 2 := by
        have hle : Module.finrank ℂ Wbar ≤ Module.finrank ℂ (V ⧸ U) := Submodule.finrank_le _
        have hne : Module.finrank ℂ Wbar ≠ Module.finrank ℂ (V ⧸ U) := by
          intro heq; exact hWb_ne_top (Submodule.eq_top_of_finrank_eq heq)
        omega
      have hWb1 : Module.finrank ℂ Wbar = 1 := by omega
      let W : Submodule ℂ V := Wbar.comap U.mkQ
      have hUW : U ≤ W := by
        intro u hu
        change U.mkQ u ∈ Wbar
        rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero U).mpr hu]
        exact Wbar.zero_mem
      have hW_inv : ∀ g, W.map (φB g) ≤ W := by
        intro g
        rintro _ ⟨v, hv, rfl⟩
        change U.mkQ (φB g v) ∈ Wbar
        have heq : U.mkQ (φB g v) = φBQ g (U.mkQ v) := rfl
        rw [heq]
        exact hWb_inv g ⟨U.mkQ v, hv, rfl⟩
      let fWU : W →ₗ[ℂ] Wbar :=
        { toFun := fun w => ⟨U.mkQ w.1, w.2⟩
          map_add' := fun a b => Subtype.ext (map_add U.mkQ a.1 b.1)
          map_smul' := fun c a => Subtype.ext (map_smul U.mkQ c a.1) }
      let fWU_lift : (W ⧸ U.comap W.subtype) →ₗ[ℂ] Wbar :=
        Submodule.liftQ (U.comap W.subtype) fWU (fun w hw => by
          apply Subtype.ext
          change U.mkQ w.1 = 0
          exact (Submodule.Quotient.mk_eq_zero U).mpr hw)
      have hWU_equiv : (W ⧸ U.comap W.subtype) ≃ₗ[ℂ] Wbar :=
        { toFun := fWU_lift
          invFun := fun y =>
            (U.comap W.subtype).mkQ ⟨Quotient.out y.1, by
              change U.mkQ (Quotient.out y.1) ∈ Wbar
              simpa [Submodule.mkQ_apply] using y.2⟩
          map_add' := fWU_lift.map_add
          map_smul' := fWU_lift.map_smul
          left_inv := fun q => by
            induction q using Submodule.Quotient.induction_on with
            | _ w =>
              have hval : (fWU_lift (Submodule.Quotient.mk w)).1 = U.mkQ w.1 := rfl
              change (U.comap W.subtype).mkQ ⟨Quotient.out (U.mkQ w.1), _⟩ = Submodule.Quotient.mk w
              rw [Submodule.mkQ_apply, Submodule.Quotient.eq]
              change Quotient.out (U.mkQ w.1) - w.1 ∈ U
              rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub]
              simp [Submodule.mkQ_apply]
          right_inv := fun y => by
            apply Subtype.ext
            dsimp only [fWU_lift]
            change U.mkQ (Quotient.out y.1) = y.1
            simp [Submodule.mkQ_apply] }
      have hWU1 : Module.finrank ℂ (W ⧸ U.comap W.subtype) = 1 := by
        rw [hWU_equiv.finrank_eq, hWb1]
      have hWdim : Module.finrank ℂ W = 2 := by
        have h1 := Submodule.finrank_quotient_add_finrank (U.comap W.subtype)
        have h2 : Module.finrank ℂ (U.comap W.subtype) = 1 := by
          have heq : (U.comap W.subtype) ≃ₗ[ℂ] U :=
            { toFun := fun x => ⟨x.1.1, x.2⟩
              invFun := fun u => ⟨⟨u.1, hUW u.2⟩, u.2⟩
              map_add' := fun _ _ => rfl
              map_smul' := fun _ _ => rfl
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
          rw [heq.finrank_eq, hU1]
        omega
      have hVW1 : Module.finrank ℂ ((⊤ : Submodule ℂ V) ⧸ W.comap (⊤ : Submodule ℂ V).subtype) = 1 := by
        have h1 := Submodule.finrank_quotient_add_finrank (W.comap (⊤ : Submodule ℂ V).subtype)
        have htop : Module.finrank ℂ (⊤ : Submodule ℂ V) = 3 := by rw [finrank_top, hVdim]
        have hW' : Module.finrank ℂ (W.comap (⊤ : Submodule ℂ V).subtype) = 2 := by
          have heq : (W.comap (⊤ : Submodule ℂ V).subtype) ≃ₗ[ℂ] W :=
            { toFun := fun x => ⟨x.1.1, x.2⟩
              invFun := fun w => ⟨⟨w.1, trivial⟩, w.2⟩
              map_add' := fun _ _ => rfl
              map_smul' := fun _ _ => rfl
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
          rw [heq.finrank_eq, hWdim]
        omega
      exact not_flag_scalar hinjB U W hUW hU_inv hW_inv
        (fun g => scalar_on_finrank_one_sub hU1 (φB g) (hU_inv g))
        (fun g => scalar_on_finrank_one_quot hUW hWU1 (φB g) (hU_inv g) (hW_inv g))
        (fun g => by
          obtain ⟨c, hc⟩ := scalar_on_finrank_one_quot le_top hVW1 (φB g) (hW_inv g) le_top
          exact ⟨c, fun v => hc v trivial⟩)
    · -- Subcase 1b: V / U is B-irreducible → U is A-invariant, A acts as scalar on U and V / U
      have hQ_irr : ∀ Wbar : Submodule ℂ (V ⧸ U), (∀ g, Wbar.map (φBQ g) ≤ Wbar) →
          Wbar = ⊥ ∨ Wbar = ⊤ := by
        intro Wbar hinv
        by_contra h
        push Not at h
        exact hred ⟨Wbar, hinv, h.1, h.2⟩
      have hU_invA : ∀ x, U.map (φA x) ≤ U := by
        intro x
        let Wbar : Submodule ℂ (V ⧸ U) := (U.map (φA x)).map U.mkQ
        have hWb_inv : ∀ g, Wbar.map (φBQ g) ≤ Wbar := by
          intro g
          rintro _ ⟨_, ⟨_, ⟨u, hu, rfl⟩, rfl⟩, rfl⟩
          refine ⟨φA x (φB g u), ⟨φB g u, hU_inv g ⟨u, hu, rfl⟩, rfl⟩, ?_⟩
          have hc := congrArg (fun f : Module.End ℂ V => f u) (hcomm x g)
          change U.mkQ (φA x (φB g u)) = U.mkQ (φB g (φA x u))
          simpa [Module.End.mul_apply] using congrArg U.mkQ hc
        have hWb_le : Module.finrank ℂ Wbar ≤ 1 := by
          calc Module.finrank ℂ Wbar
              ≤ Module.finrank ℂ (U.map (φA x)) := Submodule.finrank_map_le U.mkQ _
            _ ≤ Module.finrank ℂ U := Submodule.finrank_map_le (φA x) U
            _ = 1 := hU1
        have hWb_ne_top : Wbar ≠ ⊤ := by
          intro htop
          rw [htop, finrank_top, hQdim] at hWb_le
          omega
        have hWb_bot : Wbar = ⊥ := (hQ_irr Wbar hWb_inv).resolve_right hWb_ne_top
        rintro _ ⟨u, hu, rfl⟩
        have hmem : U.mkQ (φA x u) ∈ Wbar := ⟨φA x u, ⟨u, hu, rfl⟩, rfl⟩
        rw [hWb_bot, Submodule.mem_bot, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hmem
        exact hmem
      haveI : Nontrivial (V ⧸ U) := Module.nontrivial_of_finrank_eq_succ hQdim
      have hQ_scalar : ∀ x, ∃ c : ℂ, ∀ v : V, φA x v - c • v ∈ U := by
        intro x
        let Tx : Module.End ℂ (V ⧸ U) :=
          Submodule.mapQ U U (φA x) (fun v hv => hU_invA x ⟨v, hv, rfl⟩)
        have hTx_comm : ∀ g, Tx * φBQ g = φBQ g * Tx := by
          intro g
          apply LinearMap.ext; intro q
          induction q using Submodule.Quotient.induction_on with
          | _ v =>
            change U.mkQ (φA x (φB g v)) = U.mkQ (φB g (φA x v))
            have hc := congrArg (fun f : Module.End ℂ V => f v) (hcomm x g)
            simpa [Module.End.mul_apply] using congrArg U.mkQ hc
        obtain ⟨c, hc⟩ := schur_lemma φBQ hQ_irr Tx hTx_comm
        refine ⟨c, fun v => ?_⟩
        have h1 := congrArg (fun f : Module.End ℂ (V ⧸ U) => f (U.mkQ v)) hc
        change U.mkQ (φA x v) = c • U.mkQ v at h1
        rw [← map_smul, ← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h1
        exact h1
      exact not_two_step_scalar hinjA U hU_invA
        (fun x => scalar_on_finrank_one_sub hU1 (φA x) (hU_invA x))
        hQ_scalar
  · -- Case m = 2: dim U = 2, U is B-irreducible → U is A-invariant, A acts as scalar on U and V / U
    have hU2 : Module.finrank ℂ U = 2 := by omega
    have hU_invA : ∀ x, U.map (φA x) ≤ U := by
      intro x
      have hAx_inj : Function.Injective (φA x) := by
        intro u v huv
        have h := congrArg (φA x⁻¹) huv
        simpa [← Module.End.mul_apply, ← map_mul] using h
      have hmap_dim : Module.finrank ℂ (U.map (φA x)) = 2 := by
        rw [← (Submodule.equivMapOfInjective (φA x) hAx_inj U).finrank_eq, hU2]
      have hmap_inv : ∀ g, (U.map (φA x)).map (φB g) ≤ U.map (φA x) := by
        intro g
        rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
        refine ⟨φB g u, hU_inv g ⟨u, hu, rfl⟩, ?_⟩
        have hc := congrArg (fun f : Module.End ℂ V => f u) (hcomm x g)
        simpa [Module.End.mul_apply] using hc
      have hinf_inv : ∀ g, (U ⊓ U.map (φA x)).map (φB g) ≤ U ⊓ U.map (φA x) := by
        intro g
        rintro _ ⟨v, ⟨hv1, hv2⟩, rfl⟩
        exact ⟨hU_inv g ⟨v, hv1, rfl⟩, hmap_inv g ⟨v, hv2, rfl⟩⟩
      have hinf_pos : 0 < Module.finrank ℂ ↥(U ⊓ U.map (φA x)) := by
        have hsum := Submodule.finrank_sup_add_finrank_inf_eq U (U.map (φA x))
        have hsup_le : Module.finrank ℂ ↥(U ⊔ U.map (φA x)) ≤ 3 := by
          simpa [hVdim] using Submodule.finrank_le (U ⊔ U.map (φA x))
        omega
      have hinf_ne : U ⊓ U.map (φA x) ≠ ⊥ := by
        intro hbot
        rw [hbot, finrank_bot] at hinf_pos
        omega
      have hinf_eq : U ⊓ U.map (φA x) = U :=
        (hU_irr (U ⊓ U.map (φA x)) inf_le_left hinf_inv).resolve_left hinf_ne
      have hle : U ≤ U.map (φA x) :=
        calc U = U ⊓ U.map (φA x) := hinf_eq.symm
          _ ≤ U.map (φA x) := inf_le_right
      have heq : U = U.map (φA x) := Submodule.eq_of_le_of_finrank_eq hle (by omega)
      exact le_of_eq heq.symm
    haveI : Nontrivial U := Module.nontrivial_of_finrank_eq_succ hU2
    let φBU : F2 →* Module.End ℂ U :=
      { toFun := fun g => (φB g).restrict (fun v hv => hU_inv g ⟨v, hv, rfl⟩)
        map_one' := by ext ⟨v, hv⟩; simp
        map_mul' := fun g h => by ext ⟨v, hv⟩; simp [Module.End.mul_apply] }
    have hBU_irr : ∀ S : Submodule ℂ U, (∀ g, S.map (φBU g) ≤ S) → S = ⊥ ∨ S = ⊤ := by
      intro S hS_inv
      let S' : Submodule ℂ V := S.map U.subtype
      have hS'_le : S' ≤ U := by rintro _ ⟨u, _, rfl⟩; exact u.2
      have hS'_inv : ∀ g, S'.map (φB g) ≤ S' := by
        intro g
        rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
        exact ⟨φBU g u, hS_inv g ⟨u, hu, rfl⟩, rfl⟩
      rcases hU_irr S' hS'_le hS'_inv with hbot | htop
      · left
        rw [Submodule.eq_bot_iff]
        intro u hu
        have h0 : (u : V) ∈ S' := ⟨u, hu, rfl⟩
        rw [hbot, Submodule.mem_bot] at h0
        exact Subtype.ext h0
      · right
        rw [Submodule.eq_top_iff']
        intro u
        have h0 : (u : V) ∈ S' := by rw [htop]; exact u.2
        rcases h0 with ⟨w, hw, hwu⟩
        have : w = u := Subtype.ext hwu
        rwa [← this]
    have hA_on_U : ∀ x, ∃ c : ℂ, ∀ v ∈ U, φA x v = c • v := by
      intro x
      let Tx : Module.End ℂ U := (φA x).restrict (fun v hv => hU_invA x ⟨v, hv, rfl⟩)
      have hTx_comm : ∀ g, Tx * φBU g = φBU g * Tx := by
        intro g
        apply LinearMap.ext; rintro ⟨v, hv⟩
        apply Subtype.ext
        have hc := congrArg (fun f : Module.End ℂ V => f v) (hcomm x g)
        simpa [Tx, φBU, Module.End.mul_apply] using hc
      obtain ⟨c, hc⟩ := schur_lemma φBU hBU_irr Tx hTx_comm
      refine ⟨c, fun v hv => ?_⟩
      have h1 := congrArg (fun f : Module.End ℂ U => (f ⟨v, hv⟩ : V)) hc
      simpa [Tx] using h1
    have hVU1 : Module.finrank ℂ ((⊤ : Submodule ℂ V) ⧸ U.comap (⊤ : Submodule ℂ V).subtype) = 1 := by
      have h1 := Submodule.finrank_quotient_add_finrank (U.comap (⊤ : Submodule ℂ V).subtype)
      have htop : Module.finrank ℂ (⊤ : Submodule ℂ V) = 3 := by rw [finrank_top, hVdim]
      have hU' : Module.finrank ℂ (U.comap (⊤ : Submodule ℂ V).subtype) = 2 := by
        have heq : (U.comap (⊤ : Submodule ℂ V).subtype) ≃ₗ[ℂ] U :=
          { toFun := fun x => ⟨x.1.1, x.2⟩
            invFun := fun u => ⟨⟨u.1, trivial⟩, u.2⟩
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        rw [heq.finrank_eq, hU2]
      omega
    exact not_two_step_scalar hinjA U hU_invA hA_on_U
      (fun x => by
        obtain ⟨c, hc⟩ := scalar_on_finrank_one_quot le_top hVU1 (φA x) (hU_invA x) le_top
        exact ⟨c, fun v => hc v trivial⟩)
  · -- Case m = 3: V is B-irreducible → every φA x is scalar → A is abelian
    have hU_top : U = ⊤ := Submodule.eq_top_of_finrank_eq (by omega)
    have hV_irr : ∀ S : Submodule ℂ V, (∀ g, S.map (φB g) ≤ S) → S = ⊥ ∨ S = ⊤ := by
      intro S hS_inv
      simpa [hU_top] using hU_irr S (by rw [hU_top]; exact le_top) hS_inv
    have hA_scalar : ∀ x, ∃ c : ℂ, ∀ v : V, φA x v - c • v ∈ (⊥ : Submodule ℂ V) := by
      intro x
      obtain ⟨c, hc⟩ := schur_lemma φB hV_irr (φA x) (hcomm x)
      refine ⟨c, fun v => ?_⟩
      rw [Submodule.mem_bot, hc, LinearMap.smul_apply, Module.End.one_apply, sub_self]
    exact not_two_step_scalar hinjA ⊥ (fun _ => by simp)
      (fun _ => ⟨1, fun v hv => by rw [(Submodule.mem_bot ℂ).mp hv]; simp⟩)
      hA_scalar

end OMA.P_mo_198061

theorem OMA.solution : type_of% @OMA.S_mo_198061.main := by
  rintro ⟨f, hf⟩
  let φA : OMA.P_mo_198061.F2 →* Module.End ℂ OMA.P_mo_198061.V :=
    OMA.P_mo_198061.toEnd.comp (f.comp (MonoidHom.inl _ _))
  let φB : OMA.P_mo_198061.F2 →* Module.End ℂ OMA.P_mo_198061.V :=
    OMA.P_mo_198061.toEnd.comp (f.comp (MonoidHom.inr _ _))
  have hinjA : Function.Injective φA :=
    OMA.P_mo_198061.toEnd_injective.comp (hf.comp (fun _ _ h => (Prod.mk.inj h).1))
  have hinjB : Function.Injective φB :=
    OMA.P_mo_198061.toEnd_injective.comp (hf.comp (fun _ _ h => (Prod.mk.inj h).2))
  have hcomm : ∀ x y, φA x * φB y = φB y * φA x := by
    intro x y
    change OMA.P_mo_198061.toEnd (f (x, 1)) * OMA.P_mo_198061.toEnd (f (1, y)) =
      OMA.P_mo_198061.toEnd (f (1, y)) * OMA.P_mo_198061.toEnd (f (x, 1))
    rw [← map_mul, ← map_mul, ← map_mul, ← map_mul]
    congr 2; ext <;> simp
  exact OMA.P_mo_198061.main_linear φA φB hinjA hinjB hcomm
