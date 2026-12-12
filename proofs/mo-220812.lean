import OMAStatements.S_mo_220812
import Mathlib
-- Credit: @pankajarm
namespace OMA.X220812

open OMA.S_mo_220812

instance abGrpCommGroup (A : AbGrp) : CommGroup A.G where
  mul := A.mul
  one := A.one
  inv := A.inv
  mul_assoc := A.mul_assoc
  one_mul := A.one_mul
  mul_one a := by
    show A.mul a A.one = a
    rw [A.mul_comm]; exact A.one_mul a
  inv_mul_cancel a := by
    show A.mul (A.inv a) a = A.one
    rw [A.mul_comm]; exact A.mul_inv a
  mul_comm := A.mul_comm

section
variable (D : DworkExtData)

def fHom : D.M.G →* D.M.G := ⟨⟨D.F, D.F_one⟩, D.F_mul⟩
def aHom (σ : D.G) : D.M.G →* D.M.G := ⟨⟨D.act σ, D.act_one σ⟩, D.act_mul σ⟩
def nHom : D.M.G →* D.M.G := ⟨⟨D.norm, D.norm_one⟩, D.norm_mul⟩
def vHom : Multiplicative ℤ →* Multiplicative ℤ := 1

theorem fm (x y : D.M.G) : D.F (x * y) = D.F x * D.F y := D.F_mul x y
theorem fi (x : D.M.G) : D.F x⁻¹ = (D.F x)⁻¹ := map_inv (fHom D) x
theorem am (σ : D.G) (x y : D.M.G) : D.act σ (x * y) = D.act σ x * D.act σ y := D.act_mul σ x y
theorem ai (σ : D.G) (x : D.M.G) : D.act σ x⁻¹ = (D.act σ x)⁻¹ := map_inv (aHom D σ) x
theorem nm (x y : D.M.G) : D.norm (x * y) = D.norm x * D.norm y := D.norm_mul x y
theorem ni (x : D.M.G) : D.norm x⁻¹ = (D.norm x)⁻¹ := map_inv (nHom D) x
theorem vm (x y : D.M.G) : D.val (x * y) = D.val x + D.val y := D.val_mul x y
theorem vi (x : D.M.G) : D.val x⁻¹ = - D.val x := by
  have h : D.val (x * x⁻¹) = D.val x + D.val x⁻¹ := D.val_mul x x⁻¹
  have h1 : D.val (x * x⁻¹) = 0 := by rw [mul_inv_cancel]; exact D.val_one
  rw [h1] at h; omega
theorem f1 : D.F 1 = 1 := D.F_one
theorem n1 : D.norm 1 = 1 := D.norm_one

theorem du_iff (σ : D.G) (p y : D.M.G) :
    IsDworkUnit D σ p y ↔ D.val y = 0 ∧ D.F y = D.act σ p * p⁻¹ * y := by
  unfold IsDworkUnit
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    have h2' : D.F y * y⁻¹ = D.act σ p * p⁻¹ := h2
    rw [← h2']; group
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    show D.F y * y⁻¹ = D.act σ p * p⁻¹
    rw [h2]; group

theorem surj (u : D.M.G) (hu : D.val u = 0) : ∃ c : D.M.G, D.val c = 0 ∧ D.F c = u * c := by
  obtain ⟨c, hc, h⟩ := D.frob_unit_surj u hu
  refine ⟨c, hc, ?_⟩
  have h' : D.F c * c⁻¹ = u := h
  rw [← h']; group

theorem modn (a b : D.M.G) : ModNorm D a b ↔ ∃ l, D.F l = l ∧ a = b * D.norm l := Iff.rfl

theorem p1a (σ : D.G) (piL y : D.M.G) (hL : D.F piL = piL) (hv : D.val piL = 1)
    (hy : D.F y = D.act σ piL * piL⁻¹ * y) (piS : D.M.G) (hS1 : D.val piS = 1)
    (hS : D.F piS = D.act σ piS) : ModNorm D (D.norm piS) (D.norm y) := by
  obtain ⟨d, -, hd⟩ := surj D (piS * piL⁻¹)⁻¹ (by rw [vi, vm, vi, hS1, hv]; simp)
  rw [modn]
  refine ⟨piS * y⁻¹ * D.act σ d * d⁻¹, ?_, ?_⟩
  · simp only [fm, fi, D.act_comm_F, hL, hd, hy, hS, am, ai]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv]
    abel
  · simp only [nm, ni, D.norm_act]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv]
    abel

theorem p1b (σ : D.G) (piL y : D.M.G) (hL : D.F piL = piL) (hv : D.val piL = 1)
    (hy : D.F y = D.act σ piL * piL⁻¹ * y) (piS : D.M.G) (hS1 : D.val piS = 1)
    (hS : D.act σ (D.F piS) = piS) : ModNorm D (D.norm piS) (D.norm y)⁻¹ := by
  obtain ⟨a, -, ha⟩ := surj D (D.F piS * piL⁻¹) (by rw [vm, vi, D.F_val, hS1, hv]; simp)
  rw [modn]
  refine ⟨piS * y * D.act σ a * a⁻¹, ?_, ?_⟩
  · simp only [fm, fi, D.act_comm_F, hL, ha, hy, am, ai, hS]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv]
    abel
  · simp only [nm, ni, D.norm_act]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv]
    abel

theorem p2a (σ : D.G) (piL y : D.M.G)
    (hy : D.F y = D.act σ piL * piL⁻¹ * y) : inK D (D.norm y) := by
  refine ⟨?_, fun τ => D.act_norm τ y⟩
  rw [D.norm_comm_F, hy, nm, nm, ni, D.norm_act]
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_inv]
  abel

theorem p2b (σ : D.G) (piL y1 y2 : D.M.G)
    (hy1 : D.F y1 = D.act σ piL * piL⁻¹ * y1) (hy2 : D.F y2 = D.act σ piL * piL⁻¹ * y2) :
    ModNorm D (D.norm y1) (D.norm y2) := by
  rw [modn]
  refine ⟨y1 * y2⁻¹, ?_, ?_⟩
  · simp only [fm, fi, hy1, hy2]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv]
    abel
  · simp only [nm, ni]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv]
    abel

theorem p2c (σ : D.G) (piL y1 : D.M.G) (hL : D.F piL = piL) (hv : D.val piL = 1)
    (hy0 : D.val y1 = 0)
    (hy : D.F y1 = D.act σ piL * piL⁻¹ * y1) (piL2 : D.M.G) (hL2 : D.F piL2 = piL2)
    (hv2 : D.val piL2 = 1) :
    ∃ y2 : D.M.G, IsDworkUnit D σ piL2 y2 ∧ D.norm y2 = D.norm y1 := by
  obtain ⟨c, hc0, hc⟩ := surj D (piL2 * piL⁻¹) (by rw [vm, vi, hv2, hv]; simp)
  refine ⟨y1 * D.act σ c * c⁻¹, ?_, ?_⟩
  · rw [du_iff]
    refine ⟨?_, ?_⟩
    · rw [vm, vm, vi, D.act_val, hy0, hc0]; simp
    · simp only [fm, fi, D.act_comm_F, hL, hc, hy, am, ai]
      apply Additive.ofMul.injective
      simp only [ofMul_mul, ofMul_inv]
      abel
  · simp only [nm, ni, D.norm_act]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv]
    abel

theorem p3 (σ τ : D.G) (piL y1 y2 : D.M.G) (h1 : IsDworkUnit D σ piL y1)
    (h2 : IsDworkUnit D τ piL y2) :
    IsDworkUnit D (D.gmul σ τ) piL (D.M.mul (D.act σ y2) y1) ∧
      D.norm (D.M.mul (D.act σ y2) y1) = D.M.mul (D.norm y1) (D.norm y2) := by
  rw [du_iff] at h1 h2
  obtain ⟨h10, h1⟩ := h1
  obtain ⟨h20, h2⟩ := h2
  refine ⟨?_, ?_⟩
  · rw [du_iff]
    refine ⟨?_, ?_⟩
    · show D.val (D.act σ y2 * y1) = 0
      rw [vm, D.act_val, h10, h20]; simp
    · show D.F (D.act σ y2 * y1) = D.act (D.gmul σ τ) piL * piL⁻¹ * (D.act σ y2 * y1)
      simp only [fm, D.act_comm_F, h1, h2, am, ai, D.act_comp]
      apply Additive.ofMul.injective
      simp only [ofMul_mul, ofMul_inv]
      abel
  · show D.norm (D.act σ y2 * y1) = D.norm y1 * D.norm y2
    rw [nm, D.norm_act, mul_comm]

theorem p4 : (∀ a, ModNorm D a a) ∧
      (∀ a b, ModNorm D a b → ModNorm D b a) ∧
      (∀ a b c, ModNorm D a b → ModNorm D b c → ModNorm D a c) ∧
      (∀ a1 b1 a2 b2, ModNorm D a1 b1 → ModNorm D a2 b2 →
        ModNorm D (D.M.mul a1 a2) (D.M.mul b1 b2)) := by
  refine ⟨fun a => ?_, fun a b h => ?_, fun a b c h1 h2 => ?_, fun a1 b1 a2 b2 h1 h2 => ?_⟩
  · rw [modn]; exact ⟨1, f1 D, by rw [n1, mul_one]⟩
  · rw [modn] at h ⊢
    obtain ⟨l, hl, h⟩ := h
    refine ⟨l⁻¹, by rw [fi, hl], ?_⟩
    rw [h, ni, mul_inv_cancel_right]
  · rw [modn] at h1 h2 ⊢
    obtain ⟨l, hl, h1⟩ := h1
    obtain ⟨m, hm, h2⟩ := h2
    refine ⟨m * l, by rw [fm, hl, hm], ?_⟩
    rw [h1, h2, nm, mul_assoc]
  · rw [modn] at h1 h2 ⊢
    obtain ⟨l, hl, h1⟩ := h1
    obtain ⟨m, hm, h2⟩ := h2
    refine ⟨l * m, by rw [fm, hl, hm], ?_⟩
    show a1 * a2 = b1 * b2 * D.norm (l * m)
    rw [h1, h2, nm]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv]
    abel

end

theorem solution' : type_of% @OMA.S_mo_220812.main := by
  refine ⟨?_, ?_, fun D σ τ piL y1 y2 h1 h2 => p3 D σ τ piL y1 y2 h1 h2, fun D => p4 D⟩
  · intro D σ piL y hL hv hy
    rw [du_iff] at hy
    exact ⟨fun piS h1 h2 => p1a D σ piL y hL hv hy.2 piS h1 h2,
      fun piS h1 h2 => p1b D σ piL y hL hv hy.2 piS h1 h2⟩
  · intro D σ piL y1 hL hv hy
    rw [du_iff] at hy
    refine ⟨p2a D σ piL y1 hy.2, fun y2 h2 => ?_, fun piL2 hL2 hv2 => p2c D σ piL y1 hL hv hy.1 hy.2 piL2 hL2 hv2⟩
    rw [du_iff] at h2
    exact p2b D σ piL y1 y2 hy.2 h2.2

end OMA.X220812

theorem OMA.solution : type_of% @OMA.S_mo_220812.main := OMA.X220812.solution'
