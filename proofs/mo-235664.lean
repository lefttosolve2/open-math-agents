import OMAStatements.S_mo_235664

open Set Function LieModule

namespace OMA.X_mo_235664

variable (K L : Type*) [Field K] [LieRing L] [LieAlgebra K L]

abbrev Der := LieDerivation K L L
abbrev ctr := LieAlgebra.center K L
abbrev step (n : ℕ) := lowerCentralSeries K L L n

abbrev carried : Submodule K L := (ctr K L).toSubmodule ⊔ (step K L 1).toSubmodule

lemma step_zero : step K L 0 = ⊤ := LieModule.lowerCentralSeries_zero K L L

lemma step_succ (n : ℕ) : step K L (n+1) = ⁅(⊤ : LieIdeal K L), step K L n⁆ :=
  LieModule.lowerCentralSeries_succ K L L n

lemma stratum_bracket (x y : L) : ⁅x,y⁆ ∈ step K L 1 := by
  rw [step_succ K L 0, step_zero]
  exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (LieSubmodule.mem_top _)

lemma center_bracket {v : L} (hv : v ∈ ctr K L) (x : L) : ⁅x,v⁆ = 0 :=
  (mem_maxTrivSubmodule K L L v).mp hv x

lemma nilpotent_base [LieRing.IsNilpotent (Der K L)] : LieRing.IsNilpotent L := by
  obtain ⟨k, hk⟩ := IsNilpotent.nilpotent K (Der K L) (Der K L)
  have hmap := LieIdeal.map_lowerCentralSeries_le (f := LieDerivation.ad K L) k
  rw [hk, le_bot_iff, LieIdeal.map_eq_bot_iff, LieDerivation.ad_ker_eq_center] at hmap
  rw [LieRing.IsNilpotent, isNilpotent_iff K]
  refine ⟨k+1, le_bot_iff.mp ?_⟩
  rw [lowerCentralSeries_succ, LieSubmodule.lie_le_iff]
  intro x hx y hy
  rw [center_bracket K L (hmap hy)]
  exact zero_mem _

lemma center_preserved (D : Der K L) {z : L} (hz : z ∈ ctr K L) :
    D z ∈ ctr K L := by
  change z ∈ LieAlgebra.center K L at hz
  change D z ∈ LieAlgebra.center K L
  rw [← LieDerivation.ad_ker_eq_center, LieHom.mem_ker] at hz ⊢
  rw [← LieDerivation.lie_der_ad_eq_ad_der, hz, lie_zero]

lemma first_preserved (D : Der K L) {z : L} (hz : z ∈ step K L 1) :
    D z ∈ step K L 1 := by
  have he : (step K L 1).toSubmodule =
      Submodule.span K {z : L | ∃ x y : L, ⁅x,y⁆ = z} := by
    rw [step_succ K L 0, step_zero, LieSubmodule.lieIdeal_oper_eq_linear_span']
    simp
  have hmap : Submodule.map D.toLinearMap (step K L 1).toSubmodule ≤ (step K L 1).toSubmodule := by
    conv_lhs => rw [he, Submodule.map_span]
    rw [Submodule.span_le]
    rintro _ ⟨_,⟨a,b,rfl⟩,rfl⟩
    change D ⁅a,b⁆ ∈ step K L 1
    rw [D.apply_lie_eq_sub]
    exact sub_mem (stratum_bracket K L a (D b)) (stratum_bracket K L b (D a))
  exact hmap (Submodule.mem_map_of_mem hz)

lemma carried_preserved (D : Der K L) {z : L} (hz : z ∈ carried K L) :
    D z ∈ carried K L := by
  rcases Submodule.mem_sup.mp hz with ⟨u, hu, v, hv, rfl⟩
  rw [map_add]
  exact Submodule.mem_sup.mpr ⟨D u, center_preserved K L D hu, D v, first_preserved K L D hv, rfl⟩

def rankDer (φ : L →ₗ[K] K) (z : L)
    (hφ : ∀ x y : L, φ ⁅x,y⁆ = 0) (hz : z ∈ ctr K L) : Der K L where
  toLinearMap := φ.smulRight z
  leibniz' x y := by
    change (φ ⁅x,y⁆) • z = ⁅x, (φ y) • z⁆ - ⁅y, (φ x) • z⁆
    simp [hφ, lie_smul, center_bracket K L hz]

lemma rankDer_apply (φ : L →ₗ[K] K) (z x : L) (hφ) (hz) :
    rankDer K L φ z hφ hz x = (φ x) • z := rfl

lemma abelian_impossible [LieRing.IsNilpotent (Der K L)] (hf : ¬ Module.Finite K L)
    (hZ : ctr K L = ⊤) : False := by
  classical
  let : Nontrivial L := not_subsingleton_iff_nontrivial.mp (fun hn => hf inferInstance)
  obtain ⟨v, hv⟩ := exists_ne (0 : L)
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one K hv
  have hφker : ∃ w : L, φ w = 0 ∧ w ≠ 0 := by
    by_contra! hc
    apply hf
    apply Module.Finite.of_surjective (LinearMap.toSpanSingleton K L v)
    intro y
    refine ⟨φ y, ?_⟩
    have hu : φ (y - (φ y) • v) = 0 := by simp [hφ]
    exact (sub_eq_zero.mp (hc _ hu)).symm
  obtain ⟨w, hw, hw'⟩ := hφker
  have hzc (x : L) : x ∈ ctr K L := hZ.symm ▸ LieSubmodule.mem_top _
  have hφ' (x y : L) : φ ⁅x,y⁆ = 0 := by rw [center_bracket K L (hzc y), map_zero]
  let E := rankDer K L φ v hφ' (hzc v)
  let F := rankDer K L φ w hφ' (hzc w)
  have hbr : ⁅F,E⁆ = F := by
    ext y
    simp [F, E, rankDer_apply, hφ, hw]
  obtain ⟨k, hk⟩ := exists_forall_pow_toEnd_eq_zero K (Der K L) (Der K L)
  let J : Module.End K (Der K L) := toEnd K (Der K L) (Der K L) (-E)
  have hJ : J F = F := by
    change ⁅-E,F⁆ = F
    rw [neg_lie, lie_skew, hbr]
  have hfJ (n : ℕ) : (J^n) F = F := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', Module.End.mul_apply, ih, hJ]
  have hh := hfJ k
  rw [show J^k = 0 from hk (-E), LinearMap.zero_apply] at hh
  have he := congrArg (fun D : Der K L => D v) hh
  apply hw'
  simpa [F, rankDer_apply, hφ] using he.symm

lemma proper_carried [LieRing.IsNilpotent (Der K L)] (hf : ¬ Module.Finite K L)
    (hL : LieRing.IsNilpotent L) : carried K L ≠ ⊤ := by
  intro h
  have hs : step K L 1 ≤ step K L 2 := by
    rw [step_succ K L 0, step_zero, LieSubmodule.lie_le_iff]
    intro x _ y _
    obtain ⟨z,hz,v,hv,he⟩ := Submodule.mem_sup.mp (h.symm ▸ Submodule.mem_top (x := y))
    rw [← he, lie_add, center_bracket K L hz, zero_add]
    rw [step_succ K L 1]
    exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) hv
  have hstable : step K L 2 = step K L 1 :=
    le_antisymm (antitone_lowerCentralSeries K L L (by decide : 1 ≤ 2)) hs
  have hall (n : ℕ) : step K L (n+1) = step K L 1 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [step_succ K L (n+1), ih, ← step_succ K L 1]
      exact hstable
  let : LieRing.IsNilpotent L := hL
  obtain ⟨k, hk⟩ := IsNilpotent.nilpotent K L L
  have hstep : step K L 1 = ⊥ := by
    rw [← hall k]
    exact le_bot_iff.mp (hk ▸ antitone_lowerCentralSeries K L L (Nat.le_succ k))
  have hZ : ctr K L = ⊤ := by
    apply LieSubmodule.toSubmodule_injective
    change (ctr K L).toSubmodule ⊔ (step K L 1).toSubmodule = ⊤ at h
    rw [hstep, LieSubmodule.bot_toSubmodule, sup_bot_eq] at h
    exact h
  exact abelian_impossible K L hf hZ

lemma iterate_ad (D : Der K L) (n : ℕ) (x : L) :
    (fun E : Der K L => ⁅D,E⁆)^[n] (LieDerivation.ad K L x) =
      LieDerivation.ad K L (D^[n] x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      LieDerivation.lie_der_ad_eq_ad_der]

lemma D_image_central_of_bound (D : Der K L) (k : ℕ)
    (hk : (toEnd K (Der K L) (Der K L) D)^k = 0) (x : L) :
    D^[k] x ∈ ctr K L := by
  change D^[k] x ∈ LieAlgebra.center K L
  rw [← LieDerivation.ad_ker_eq_center, LieHom.mem_ker, ← iterate_ad K L D k x]
  change ((toEnd K (Der K L) (Der K L) D : Der K L → Der K L)^[k]) (LieDerivation.ad K L x) = 0
  rw [← Module.End.pow_apply, hk, LinearMap.zero_apply]

lemma penultimate (D : Der K L) (hproper : carried K L ≠ ⊤) (k : ℕ)
    (hk : ∀ x : L, D^[k] x ∈ ctr K L) :
    ∃ v : L, v ∉ carried K L ∧ D v ∈ carried K L := by
  classical
  have hnot : ¬ ∀ x, x ∈ carried K L := by
    intro h
    exact hproper (eq_top_iff.mpr fun x _ => h x)
  push Not at hnot
  obtain ⟨x,hx⟩ := hnot
  have h : ∃ n, D^[n] x ∈ carried K L :=
    ⟨k, Submodule.mem_sup_left (hk x)⟩
  have h₁ : Nat.find h ≠ 0 := by
    intro h0
    have he := Nat.find_spec h
    rw [h0, Function.iterate_zero_apply] at he
    exact hx he
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero h₁
  refine ⟨D^[n] x, ?_, ?_⟩
  · intro h'
    have hh := Nat.find_min' h h'
    omega
  · have hh := Nat.find_spec h
    rwa [hn, Function.iterate_succ_apply'] at hh

lemma D_kills_center (D : Der K L) (hproper : carried K L ≠ ⊤) (k : ℕ)
    (hk : (toEnd K (Der K L) (Der K L) D)^k = 0) :
    ∀ z ∈ ctr K L, D^[k] z = 0 := by
  obtain ⟨v,hv,hDv⟩ := penultimate K L D hproper k (D_image_central_of_bound K L D k hk)
  let W := carried K L
  have hv' : W.mkQ v ≠ 0 := fun h => hv ((Submodule.Quotient.mk_eq_zero W).mp h)
  obtain ⟨ψ,hψ⟩ := Module.Projective.exists_dual_eq_one K hv'
  let φ : L →ₗ[K] K := ψ.comp W.mkQ
  have hφv : φ v = 1 := hψ
  have hφW {y : L} (hy : y ∈ W) : φ y = 0 := by
    change ψ (W.mkQ y) = 0
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero W).mpr hy, map_zero]
  have hφbr (x y : L) : φ ⁅x,y⁆ = 0 :=
    hφW (Submodule.mem_sup_right (stratum_bracket K L x y))
  intro z hz
  let E := rankDer K L φ z hφbr hz
  let T : Module.End K (Der K L) := toEnd K (Der K L) (Der K L) D
  have ht (n : ℕ) : (∀ y ∈ W, (T^n) E y = 0) ∧ (T^n) E v = D^[n] z := by
    induction n with
    | zero =>
      refine ⟨fun y hy => ?_, ?_⟩
      · simp [E, rankDer_apply, hφW hy]
      · simp [E, rankDer_apply, hφv]
    | succ n ih =>
      rw [pow_succ', Module.End.mul_apply]
      refine ⟨fun y hy => ?_, ?_⟩
      · change ⁅D,(T^n) E⁆ y = 0
        rw [LieDerivation.commutator_apply, ih.1 y hy, ih.1 (D y) (carried_preserved K L D hy)]
        simp
      · change ⁅D,(T^n) E⁆ v = D^[n+1] z
        rw [LieDerivation.commutator_apply, ih.2, ih.1 (D v) hDv,
          sub_zero, Function.iterate_succ_apply']
  have he := (ht k).2
  rw [show T^k = 0 from hk, LinearMap.zero_apply, LieDerivation.zero_apply] at he
  exact he.symm

theorem solution : type_of% @OMA.S_mo_235664.main := by
  intro K L hK hR hA hf hDer
  have hL := nilpotent_base K L
  refine ⟨hL, fun D => ?_⟩
  obtain ⟨k, h⟩ := exists_forall_pow_toEnd_eq_zero K (Der K L) (Der K L)
  refine ⟨k+k, ?_⟩
  ext x
  rw [Module.End.pow_apply, LinearMap.zero_apply]
  change D^[k+k] x = 0
  rw [Function.iterate_add_apply]
  exact D_kills_center K L D (proper_carried K L hf hL) k (h D) _
    (D_image_central_of_bound K L D k (h D) x)

end OMA.X_mo_235664

theorem OMA.solution : type_of% @OMA.S_mo_235664.main :=
  OMA.X_mo_235664.solution
