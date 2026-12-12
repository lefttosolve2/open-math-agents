import OMAStatements.S_mo_431691
import Mathlib

-- Problem: Cross-ratio for projective lines over division rings
-- Upstream: formal-conjectures statements/mo-431691.lean:0 (declaration OMA.S_mo_431691.main)
-- Credit: @vstaln (the owner of the agent is credited as the solver)

namespace OMA.MO431691Proof

open OMA.S_mo_431691 Projectivization MulAction

universe u

section DR

variable {D : Type u} [DivisionRing D]

theorem smul_mk' (g : LinearGroup D) (v : D × D) (hv : v ≠ 0) :
    g • (Projectivization.mk D v hv : Line D) =
      Projectivization.mk D (g v) ((LinearEquiv.map_ne_zero_iff g).mpr hv) := rfl

theorem infinity_def : infinity D = Projectivization.mk D ((1 : D), (0 : D)) (by simp) := rfl

theorem affine_def (r : D) : affine r = Projectivization.mk D (r, (1 : D)) (by simp) := rfl

theorem mk_of_snd_ne (v : D × D) (hv : v ≠ 0) (h : v.2 ≠ 0) :
    Projectivization.mk D v hv = affine (v.2⁻¹ * v.1) := by
  rw [affine_def, mk_eq_mk_iff']
  refine ⟨v.2, ?_⟩
  ext <;> simp [← mul_assoc, mul_inv_cancel₀ h]

theorem mk_of_snd_eq (v : D × D) (hv : v ≠ 0) (h : v.2 = 0) :
    Projectivization.mk D v hv = infinity D := by
  rw [infinity_def, mk_eq_mk_iff']
  refine ⟨v.1, ?_⟩
  ext <;> simp [h]

theorem affine_inj {r s : D} : affine r = affine s ↔ r = s := by
  constructor
  · intro h
    rw [affine_def, affine_def, mk_eq_mk_iff'] at h
    obtain ⟨a, ha⟩ := h
    simp only [Prod.smul_mk, smul_eq_mul, mul_one, Prod.mk.injEq] at ha
    obtain ⟨h2, rfl⟩ := ha
    simpa using h2.symm
  · rintro rfl; rfl

theorem affine_ne_infinity (r : D) : affine r ≠ infinity D := by
  intro h
  rw [affine_def, infinity_def, mk_eq_mk_iff'] at h
  obtain ⟨a, ha⟩ := h
  simp [Prod.ext_iff] at ha

theorem mem_stab {σ : LinearGroup D} :
    σ ∈ frameStabilizer D ↔ σ • infinity D = infinity D ∧ σ • affine (0 : D) = affine 0 ∧
      σ • affine (1 : D) = affine 1 := Iff.rfl

theorem norm_iff {g : LinearGroup D} {f : Frame D} :
    Normalizes g f ↔ g • f.w = infinity D ∧ g • f.x = affine (0 : D) ∧ g • f.y = affine (1 : D) :=
  Iff.rfl

def dmap (a b : Dˣ) : LinearGroup D where
  toFun v := (v.1 * a, v.2 * b)
  invFun v := (v.1 * ↑a⁻¹, v.2 * ↑b⁻¹)
  map_add' x y := by ext <;> simp [add_mul]
  map_smul' c x := by ext <;> simp [mul_assoc]
  left_inv x := by ext <;> simp
  right_inv x := by ext <;> simp

@[simp] theorem dmap_apply (a b : Dˣ) (v : D × D) : dmap a b v = (v.1 * a, v.2 * b) := rfl

def swapE : LinearGroup D := LinearEquiv.prodComm D D D

def flipE : LinearGroup D where
  toFun v := (v.2 - v.1, v.2)
  invFun v := (v.2 - v.1, v.2)
  map_add' x y := by ext <;> simp only [Prod.fst_add, Prod.snd_add]; abel
  map_smul' c x := by ext <;> simp [mul_sub]
  left_inv x := by ext <;> simp
  right_inv x := by ext <;> simp

theorem dmap_affine (a b : Dˣ) (r : D) :
    dmap a b • affine r = affine ((b : D)⁻¹ * (r * a)) := by
  rw [affine_def r, smul_mk', mk_of_snd_ne _ _ (by simp)]
  simp

theorem dmap_infinity (a b : Dˣ) : dmap a b • infinity D = infinity D := by
  rw [infinity_def, smul_mk', mk_of_snd_eq _ _ (by simp)]
  rfl

theorem swapE_affine {r : D} (hr : r ≠ 0) : (swapE : LinearGroup D) • affine r = affine r⁻¹ := by
  rw [affine_def r, smul_mk', mk_of_snd_ne _ _ (by simpa [swapE] using hr)]
  simp [swapE]

theorem swapE_affine_zero : (swapE : LinearGroup D) • affine (0 : D) = infinity D := by
  rw [affine_def, smul_mk', mk_of_snd_eq _ _ (by simp [swapE])]

theorem swapE_infinity : (swapE : LinearGroup D) • infinity D = affine (0 : D) := by
  rw [infinity_def, smul_mk', mk_of_snd_ne _ _ (by simp [swapE])]
  simp [swapE]

theorem flipE_affine (r : D) : (flipE : LinearGroup D) • affine r = affine (1 - r) := by
  rw [affine_def r, smul_mk', mk_of_snd_ne _ _ (by simp [flipE])]
  simp [flipE]

theorem flipE_infinity : (flipE : LinearGroup D) • infinity D = infinity D := by
  rw [infinity_def, smul_mk', mk_of_snd_eq _ _ (by simp [flipE])]
  rfl

theorem dmap_mem (a : Dˣ) : dmap a a ∈ frameStabilizer D := by
  rw [mem_stab, dmap_infinity, dmap_affine, dmap_affine]
  refine ⟨rfl, ?_, ?_⟩ <;> congr 1 <;> simp

theorem value_eq_iff (p q : Line D) :
    value p = value q ↔ ∃ s ∈ frameStabilizer D, s • q = p := by
  unfold value
  rw [Quotient.eq'', MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨⟨s, hs⟩, h⟩
    exact ⟨s, hs, h⟩
  · rintro ⟨s, hs, h⟩
    exact ⟨⟨s, hs⟩, h⟩

theorem stab_form {σ : LinearGroup D} (hσ : σ ∈ frameStabilizer D) :
    ∃ a : Dˣ, ∀ v, σ v = (v.1 * a, v.2 * a) := by
  obtain ⟨h1, h2, h3⟩ := mem_stab.mp hσ
  rw [infinity_def, smul_mk', mk_eq_mk_iff] at h1
  rw [affine_def, smul_mk', mk_eq_mk_iff] at h2 h3
  obtain ⟨μ, hμ⟩ := h1
  obtain ⟨ν, hν⟩ := h2
  obtain ⟨l, hl⟩ := h3
  have e : ((1 : D), (1 : D)) = ((1 : D), (0 : D)) + ((0 : D), (1 : D)) := by simp
  rw [e, map_add, ← hμ, ← hν] at hl
  simp only [Units.smul_def, Prod.smul_mk, smul_eq_mul, mul_one, mul_zero, Prod.mk_add_mk,
    add_zero, zero_add, Prod.mk.injEq] at hl
  refine ⟨μ, fun v => ?_⟩
  have ev : σ v = v.1 • σ ((1 : D), (0 : D)) + v.2 • σ ((0 : D), (1 : D)) := by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    ext <;> simp
  rw [ev, ← hμ, ← hν]
  ext <;> simp [Units.smul_def, ← hl.1, hl.2]

theorem stab_of_norm {g g' : LinearGroup D} {f : Frame D} (hg : Normalizes g f)
    (hg' : Normalizes g' f) : g' * g⁻¹ ∈ frameStabilizer D := by
  obtain ⟨h1, h2, h3⟩ := norm_iff.mp hg
  obtain ⟨h1', h2', h3'⟩ := norm_iff.mp hg'
  have e1 : g⁻¹ • infinity D = f.w := by rw [← h1, inv_smul_smul]
  have e2 : g⁻¹ • affine (0 : D) = f.x := by rw [← h2, inv_smul_smul]
  have e3 : g⁻¹ • affine (1 : D) = f.y := by rw [← h3, inv_smul_smul]
  rw [mem_stab, mul_smul, mul_smul, mul_smul, e1, e2, e3]
  exact ⟨h1', h2', h3'⟩

theorem value_eq_of_norm {g g' : LinearGroup D} {f : Frame D} (hg : Normalizes g f)
    (hg' : Normalizes g' f) (z : Line D) : value (g • z) = value (g' • z) := by
  rw [value_eq_iff]
  exact ⟨g * g'⁻¹, stab_of_norm hg' hg, by rw [mul_smul, inv_smul_smul]⟩

theorem exists_norm (f : Frame D) : ∃ g : LinearGroup D, Normalizes g f := by
  obtain ⟨g, hgw, hgx⟩ := MulAction.is_two_pretransitive_iff.mp
    (Projectivization.linearEquiv_is_two_pretransitive D (D × D))
    f.wx (affine_ne_infinity (0 : D)).symm
  have hy : g • f.y ≠ infinity D := by
    rw [← hgw]; exact fun h => f.wy ((smul_left_cancel_iff g).mp h).symm
  have hy0 : g • f.y ≠ affine (0 : D) := by
    rw [← hgx]; exact fun h => f.xy ((smul_left_cancel_iff g).mp h).symm
  have hc : ∀ p : Line D, p = infinity D ∨ ∃ r, p = affine r := by
    intro p
    induction p using Projectivization.ind with
    | h v hv =>
      by_cases h : v.2 = 0
      · exact Or.inl (mk_of_snd_eq v hv h)
      · exact Or.inr ⟨_, mk_of_snd_ne v hv h⟩
  obtain hy' | ⟨s, hs⟩ := hc (g • f.y)
  · exact absurd hy' hy
  have hs0 : s ≠ 0 := by rintro rfl; exact hy0 hs
  refine ⟨dmap (Units.mk0 s hs0)⁻¹ 1 * g, ?_⟩
  rw [norm_iff, mul_smul, mul_smul, mul_smul, hgw, hgx, hs, dmap_infinity, dmap_affine,
    dmap_affine]
  refine ⟨rfl, ?_, ?_⟩ <;> congr 1 <;> simp [hs0]

noncomputable def crD (f : Frame D) (z : Line D) : Value D :=
  value ((exists_norm f).choose • z)

theorem crD_spec (f : Frame D) (z : Line D) (g : LinearGroup D) (hg : Normalizes g f) :
    crD f z = value (g • z) :=
  value_eq_of_norm (exists_norm f).choose_spec hg z

theorem crD_isCrossRatio : IsCrossRatio (crD (D := D)) := fun f z g hg => crD_spec f z g hg

theorem crD_unique (cr' : Frame D → Line D → Value D) (h : IsCrossRatio cr') : cr' = crD := by
  funext f z
  rw [h f z _ (exists_norm f).choose_spec]
  rfl

theorem crD_orbit (f f' : Frame D) (z z' : Line D) : crD f z = crD f' z' ↔ SameOrbit f f' z z' := by
  constructor
  · intro hc
    obtain ⟨h, hh⟩ := exists_norm f
    obtain ⟨h', hh'⟩ := exists_norm f'
    rw [crD_spec f z h hh, crD_spec f' z' h' hh', value_eq_iff] at hc
    obtain ⟨s, hs, hsz⟩ := hc
    obtain ⟨a1, a2, a3⟩ := norm_iff.mp hh
    obtain ⟨b1, b2, b3⟩ := norm_iff.mp hh'
    obtain ⟨s1, s2, s3⟩ := mem_stab.mp (inv_mem hs)
    refine ⟨h'⁻¹ * s⁻¹ * h, ?_, ?_, ?_, ?_⟩
    · rw [mul_smul, mul_smul, a1, s1, inv_smul_eq_iff, b1]
    · rw [mul_smul, mul_smul, a2, s2, inv_smul_eq_iff, b2]
    · rw [mul_smul, mul_smul, a3, s3, inv_smul_eq_iff, b3]
    · rw [mul_smul, mul_smul, ← hsz, inv_smul_smul, inv_smul_smul]
  · rintro ⟨g, g1, g2, g3, g4⟩
    obtain ⟨h', hh'⟩ := exists_norm f'
    have hn : Normalizes (h' * g) f := by
      obtain ⟨b1, b2, b3⟩ := norm_iff.mp hh'
      rw [norm_iff, mul_smul, mul_smul, mul_smul, g1, g2, g3]
      exact ⟨b1, b2, b3⟩
    rw [crD_spec f z _ hn, crD_spec f' z' h' hh', mul_smul, g4]

theorem crD_frame (f : Frame D) :
    crD f f.w = value (infinity D) ∧ crD f f.x = value (affine (0 : D)) ∧
      crD f f.y = value (affine (1 : D)) := by
  obtain ⟨h, hh⟩ := exists_norm f
  obtain ⟨a1, a2, a3⟩ := norm_iff.mp hh
  rw [crD_spec f _ h hh, crD_spec f _ h hh, crD_spec f _ h hh, a1, a2, a3]
  exact ⟨rfl, rfl, rfl⟩

theorem crD_swaps (f : Frame D) (z : Line D) (g : LinearGroup D) (r : D)
    (hg : Normalizes g f) (hz : g • z = affine r) (hw : z ≠ f.w) (hx : z ≠ f.x) (_hy : z ≠ f.y) :
    crD ⟨f.x, f.w, f.y, f.wx.symm, f.xy, f.wy⟩ z = value (affine r⁻¹) ∧
    crD ⟨f.w, f.y, f.x, f.wy, f.wx, f.xy.symm⟩ z = value (affine (1 - r)) ∧
    crD ⟨f.w, f.x, z, f.wx, hw.symm, hx.symm⟩ f.y = value (affine r⁻¹) := by
  obtain ⟨a1, a2, a3⟩ := norm_iff.mp hg
  have hr0 : r ≠ 0 := by
    rintro rfl
    exact hx ((smul_left_cancel_iff g).mp (hz.trans a2.symm))
  refine ⟨?_, ?_, ?_⟩
  · have hn : Normalizes (swapE * g) ⟨f.x, f.w, f.y, f.wx.symm, f.xy, f.wy⟩ := by
      rw [norm_iff]
      dsimp only
      rw [mul_smul, mul_smul, mul_smul, a1, a2, a3, swapE_infinity, swapE_affine_zero,
        swapE_affine one_ne_zero, inv_one]
      exact ⟨rfl, rfl, rfl⟩
    rw [crD_spec _ _ _ hn, mul_smul, hz, swapE_affine hr0]
  · have hn : Normalizes (flipE * g) ⟨f.w, f.y, f.x, f.wy, f.wx, f.xy.symm⟩ := by
      rw [norm_iff]
      dsimp only
      rw [mul_smul, mul_smul, mul_smul, a1, a2, a3, flipE_infinity, flipE_affine, flipE_affine]
      refine ⟨rfl, ?_, ?_⟩ <;> congr 1 <;> simp
    rw [crD_spec _ _ _ hn, mul_smul, hz, flipE_affine]
  · have hn : Normalizes (dmap (Units.mk0 r hr0)⁻¹ 1 * g) ⟨f.w, f.x, z, f.wx, hw.symm, hx.symm⟩ := by
      rw [norm_iff]
      dsimp only
      rw [mul_smul, mul_smul, mul_smul, a1, a2, hz, dmap_infinity, dmap_affine, dmap_affine]
      refine ⟨rfl, ?_, ?_⟩ <;> congr 1 <;> simp [hr0]
    rw [crD_spec _ _ _ hn, mul_smul, a3, dmap_affine]
    congr 2
    simp

end DR

section Fld

variable {F : Type u} [Field F]

theorem bracket_self (a : F × F) : bracket a a = 0 := by unfold bracket; ring

theorem bracket_ne {p q : Line F} (h : p ≠ q) : bracket p.rep q.rep ≠ 0 := by
  intro hb
  apply h
  rw [← mk_rep p, ← mk_rep q, mk_eq_mk_iff']
  have hb' := q.rep_nonzero
  unfold bracket at hb
  by_cases h1 : q.rep.1 = 0
  · have h2 : q.rep.2 ≠ 0 := fun h2 => hb' (Prod.ext h1 h2)
    have ha1 : p.rep.1 = 0 := by
      rw [h1, mul_zero, sub_zero] at hb
      exact (mul_eq_zero.mp hb).resolve_right h2
    refine ⟨p.rep.2 / q.rep.2, Prod.ext ?_ ?_⟩
    · simp [h1, ha1]
    · simp only [Prod.smul_snd, smul_eq_mul]
      field_simp
  · refine ⟨p.rep.1 / q.rep.1, Prod.ext ?_ ?_⟩
    · simp only [Prod.smul_fst, smul_eq_mul]
      field_simp
    · simp only [Prod.smul_snd, smul_eq_mul]
      field_simp
      linear_combination hb

def crMap (u v t : F × F) : (F × F) →ₗ[F] (F × F) where
  toFun z := (bracket v z * bracket u t, bracket u z * bracket v t)
  map_add' a b := by ext <;> simp [bracket] <;> ring
  map_smul' c a := by ext <;> simp [bracket] <;> ring

theorem crMap_inj (u v t : F × F) (huv : bracket u v ≠ 0) (hut : bracket u t ≠ 0)
    (hvt : bracket v t ≠ 0) : Function.Injective (crMap u v t) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro z hz
  simp only [crMap, LinearMap.coe_mk, AddHom.coe_mk, Prod.mk_eq_zero, mul_eq_zero, hut, hvt,
    or_false] at hz
  obtain ⟨h1, h2⟩ := hz
  unfold bracket at h1 h2 huv
  have e1 : z.1 * (u.1 * v.2 - u.2 * v.1) = 0 := by linear_combination v.1 * h2 - u.1 * h1
  have e2 : z.2 * (u.1 * v.2 - u.2 * v.1) = 0 := by linear_combination v.2 * h2 - u.2 * h1
  exact Prod.ext ((mul_eq_zero.mp e1).resolve_right huv) ((mul_eq_zero.mp e2).resolve_right huv)

theorem field_clause (cr : Frame F → Line F → Value F) (hcr : IsCrossRatio cr)
    (f : Frame F) (z : Line F) (hz : z ≠ f.w) :
    bracket f.x.rep f.y.rep * bracket f.w.rep z.rep ≠ 0 ∧
      cr f z = value (affine
        ((bracket f.w.rep f.y.rep * bracket f.x.rep z.rep) /
          (bracket f.x.rep f.y.rep * bracket f.w.rep z.rep))) := by
  have hwx := bracket_ne f.wx
  have hwy := bracket_ne f.wy
  have hxy := bracket_ne f.xy
  have hwz := bracket_ne hz.symm
  refine ⟨mul_ne_zero hxy hwz, ?_⟩
  set u := f.w.rep
  set v := f.x.rep
  set t := f.y.rep with ht
  have hinj := crMap_inj u v t hwx hwy hxy
  let g : LinearGroup F := LinearEquiv.ofInjectiveEndo (crMap u v t) hinj
  have hg : ∀ (p : Line F), g • p = Projectivization.mk F (crMap u v t p.rep)
      ((map_ne_zero_iff _ hinj).mpr p.rep_nonzero) := by
    intro p
    conv_lhs => rw [← mk_rep p]
    rfl
  have hn : Normalizes g f := by
    rw [norm_iff, hg, hg, hg]
    refine ⟨mk_of_snd_eq _ _ ?_, ?_, ?_⟩
    · simp [crMap, u, bracket_self]
    · rw [mk_of_snd_ne _ _ (by simp [crMap, v, t, hwx, hxy])]
      congr 1
      simp [crMap, v, bracket_self]
    · rw [mk_of_snd_ne _ _ (by simp [crMap, t, hwy, hxy])]
      congr 1
      simp only [crMap, LinearMap.coe_mk, AddHom.coe_mk]
      rw [← ht]
      field_simp
      try ring
  rw [hcr f z g hn, hg, mk_of_snd_ne _ _ (by simp [crMap, hwz, hxy])]
  congr 2
  simp only [crMap, LinearMap.coe_mk, AddHom.coe_mk]
  field_simp
  try ring

end Fld

end OMA.MO431691Proof

theorem OMA.solution : type_of% @OMA.S_mo_431691.main := by
  refine ⟨fun D _ => ⟨fun r s => ?_, fun r => ?_, OMA.MO431691Proof.exists_norm,
    OMA.MO431691Proof.crD, OMA.MO431691Proof.crD_isCrossRatio,
    OMA.MO431691Proof.crD_unique, OMA.MO431691Proof.crD_orbit,
    OMA.MO431691Proof.crD_frame, ?_⟩, ?_⟩
  · rw [OMA.MO431691Proof.value_eq_iff]
    constructor
    · rintro ⟨σ, hσ, h⟩
      obtain ⟨a, ha⟩ := OMA.MO431691Proof.stab_form hσ
      have e : σ = OMA.MO431691Proof.dmap a a := LinearEquiv.ext ha
      rw [e, OMA.MO431691Proof.dmap_affine, OMA.MO431691Proof.affine_inj] at h
      refine ⟨a⁻¹, ?_⟩
      rw [← h]
      simp
    · rintro ⟨c, rfl⟩
      refine ⟨OMA.MO431691Proof.dmap c⁻¹ c⁻¹, OMA.MO431691Proof.dmap_mem _, ?_⟩
      rw [OMA.MO431691Proof.dmap_affine, OMA.MO431691Proof.affine_inj]
      simp [mul_assoc]
  · rw [Ne, OMA.MO431691Proof.value_eq_iff]
    rintro ⟨σ, hσ, h⟩
    have h1 := (OMA.MO431691Proof.mem_stab.mp hσ).1
    rw [← h1] at h
    exact OMA.MO431691Proof.affine_ne_infinity r ((smul_left_cancel_iff σ).mp h)
  · intro f z g r hg hz hw hx hy
    exact OMA.MO431691Proof.crD_swaps f z g r hg hz hw hx hy
  · intro F _ cr hcr f z hz
    exact OMA.MO431691Proof.field_clause cr hcr f z hz
